/**
 * LR(0) Parser Studio — Core Algorithm Implementation
 */

// ===== Example Grammars =====
const EXAMPLES = {
  expr: {
    start: 'E',
    rules: [
      { lhs: 'E', rhs: 'E + T' },
      { lhs: 'E', rhs: 'E - T' },
      { lhs: 'E', rhs: 'T' },
      { lhs: 'T', rhs: 'T * F' },
      { lhs: 'T', rhs: 'T / F' },
      { lhs: 'T', rhs: 'F' },
      { lhs: 'F', rhs: '( E )' },
      { lhs: 'F', rhs: 'id' },
    ],
    defaultInput: 'id + id * id',
  },
  simple: {
    start: 'S',
    rules: [
      { lhs: 'S', rhs: 'A a' },
      { lhs: 'S', rhs: 'b' },
      { lhs: 'A', rhs: 'a' },
    ],
    defaultInput: 'a a',
  },
  parens: {
    start: 'S',
    rules: [
      { lhs: 'S', rhs: 'S S' },
      { lhs: 'S', rhs: '( S )' },
      { lhs: 'S', rhs: 'a' },
    ],
    defaultInput: '( a ) a',
  },
  ifelse: {
    start: 'S',
    rules: [
      { lhs: 'S', rhs: 'if E then S' },
      { lhs: 'S', rhs: 'if E then S else S' },
      { lhs: 'S', rhs: 'other' },
      { lhs: 'E', rhs: 'id' },
    ],
    defaultInput: 'if id then if id then other else other',
  },
};

// ===== Global State =====
let grammar = null;
let lrData = null;
let parseSession = null;
let autoTimer = null;

// ===== DOM Refs =====
const $ = (sel) => document.querySelector(sel);
const $$ = (sel) => document.querySelectorAll(sel);

// ===== Grammar Utilities =====
function isNonTerminal(sym) {
  return /^[A-Z][A-Za-z0-9']*$/.test(sym);
}

function tokenizeRhs(rhs) {
  const tokens = [];
  let i = 0;
  while (i < rhs.length) {
    if (rhs[i] === ' ') { i++; continue; }
    if (rhs[i] === "'") {
      let j = i + 1;
      while (j < rhs.length && rhs[j] !== "'") j++;
      tokens.push(rhs.slice(i, j + 1));
      i = j + 1;
      continue;
    }
    let j = i;
    while (j < rhs.length && rhs[j] !== ' ') j++;
    tokens.push(rhs.slice(i, j));
    i = j;
  }
  return tokens;
}

function parseGrammarFromUI() {
  const rows = $$('.production-row');
  const rules = [];
  let start = null;

  for (const row of rows) {
    const lhs = row.querySelector('.lhs').value.trim();
    const rhs = row.querySelector('.rhs').value.trim();
    if (!lhs || !rhs) continue;
    if (!start) start = lhs;
    rules.push({ lhs, rhs });
  }

  if (rules.length === 0) throw new Error('Add at least one production rule.');
  return buildGrammar(start, rules);
}

function buildGrammar(startSymbol, rules) {
  const productions = [];
  const nonTerminals = new Set();
  const terminals = new Set();

  // Augmented start
  const augStart = `${startSymbol}'`;
  productions.push({ lhs: augStart, rhs: [startSymbol], index: 0, display: `${augStart} → ${startSymbol}` });
  nonTerminals.add(augStart);

  rules.forEach(({ lhs, rhs }) => {
    const body = tokenizeRhs(rhs);
    if (body.length === 0) body.push('ε');
    productions.push({
      lhs,
      rhs: body,
      index: productions.length,
      display: `${lhs} → ${body.join(' ')}`,
    });
    nonTerminals.add(lhs);
    body.forEach((s) => {
      if (s !== 'ε' && !isNonTerminal(s)) terminals.add(s);
    });
  });

  nonTerminals.add(startSymbol);
  terminals.add('$');

  return {
    startSymbol,
    augStart,
    productions,
    nonTerminals: [...nonTerminals],
    terminals: [...terminals].filter((t) => t !== '$').sort((a, b) => a.localeCompare(b)),
    originalRules: rules,
  };
}

// ===== LR(0) Item Representation =====
function itemKey(prodIndex, dot) {
  return `${prodIndex}:${dot}`;
}

function parseItemKey(key) {
  const [p, d] = key.split(':');
  return { prodIndex: +p, dot: +d };
}

function getItemDisplay(grammar, prodIndex, dot) {
  const prod = grammar.productions[prodIndex];
  const parts = prod.rhs.map((s, i) => (i === dot ? '•' : s));
  if (dot === prod.rhs.length) parts.push('•');
  return `${prod.lhs} → ${parts.join(' ')}`;
}

function closure(grammar, itemKeys) {
  const set = new Set(itemKeys);
  let changed = true;

  while (changed) {
    changed = false;
    for (const key of [...set]) {
      const { prodIndex, dot } = parseItemKey(key);
      const prod = grammar.productions[prodIndex];
      if (dot >= prod.rhs.length) continue;
      const next = prod.rhs[dot];
      if (!isNonTerminal(next)) continue;

      for (const p of grammar.productions) {
        if (p.lhs === next) {
          const nk = itemKey(p.index, 0);
          if (!set.has(nk)) { set.add(nk); changed = true; }
        }
      }
    }
  }
  return set;
}

function gotoSet(grammar, itemKeys, symbol) {
  const moved = new Set();
  for (const key of itemKeys) {
    const { prodIndex, dot } = parseItemKey(key);
    const prod = grammar.productions[prodIndex];
    if (dot < prod.rhs.length && prod.rhs[dot] === symbol) {
      moved.add(itemKey(prodIndex, dot + 1));
    }
  }
  if (moved.size === 0) return null;
  return closure(grammar, moved);
}

function setsEqual(a, b) {
  if (a.size !== b.size) return false;
  for (const x of a) if (!b.has(x)) return false;
  return true;
}

function setKey(set) {
  return [...set].sort().join('|');
}

// ===== Build LR(0) Automaton =====
function buildLR0(grammar) {
  const I0 = closure(grammar, [itemKey(0, 0)]);
  const states = [I0];
  const stateMap = new Map([[setKey(I0), 0]]);
  const transitions = [];
  const queue = [0];

  const allSymbols = [
    ...grammar.terminals.filter((t) => t !== '$'),
    ...grammar.nonTerminals,
  ];

  while (queue.length > 0) {
    const si = queue.shift();
    const I = states[si];

    for (const sym of allSymbols) {
      const J = gotoSet(grammar, I, sym);
      if (!J) continue;

      const key = setKey(J);
      let sj;
      if (stateMap.has(key)) {
        sj = stateMap.get(key);
      } else {
        sj = states.length;
        states.push(J);
        stateMap.set(key, sj);
        queue.push(sj);
      }
      transitions.push({ from: si, symbol: sym, to: sj });
    }
  }

  const action = {};
  const goto = {};
  const conflicts = [];

  for (let i = 0; i < states.length; i++) {
    action[i] = {};
    goto[i] = {};
  }

  for (const t of transitions) {
    if (isNonTerminal(t.symbol)) {
      if (goto[t.from][t.symbol] !== undefined && goto[t.from][t.symbol] !== t.to) {
        conflicts.push(`GOTO conflict in state ${t.from} on ${t.symbol}`);
      }
      goto[t.from][t.symbol] = t.to;
    } else {
      const entry = `s${t.to}`;
      if (action[t.from][t.symbol] !== undefined) {
        conflicts.push(`Shift conflict in state ${t.from} on '${t.symbol}': ${action[t.from][t.symbol]} vs ${entry}`);
      }
      action[t.from][t.symbol] = entry;
    }
  }

  for (let i = 0; i < states.length; i++) {
    for (const key of states[i]) {
      const { prodIndex, dot } = parseItemKey(key);
      const prod = grammar.productions[prodIndex];

      if (dot < prod.rhs.length) continue;

      if (prodIndex === 0) {
        if (action[i]['$'] !== undefined) {
          conflicts.push(`Accept/shift conflict in state ${i} on $`);
        }
        action[i]['$'] = 'acc';
        continue;
      }

      const r = `r${prodIndex}`;
      const reduceLookaheads = [...grammar.terminals, '$'];
      for (const term of reduceLookaheads) {
        if (action[i][term] !== undefined) {
          conflicts.push(`Reduce/shift conflict in state ${i} on '${term}': ${action[i][term]} vs ${r}`);
        }
        action[i][term] = r;
      }
    }
  }

  return { states, transitions, action, goto, conflicts };
}

// ===== UI: Grammar Editor =====
function renderGrammarEditor(rules) {
  const editor = $('#grammarEditor');
  editor.innerHTML = '';
  rules.forEach((rule, idx) => addProductionRow(rule.lhs, rule.rhs, idx === 0));
}

function addProductionRow(lhs = 'A', rhs = 'a', isFirst = false) {
  const editor = $('#grammarEditor');
  const row = document.createElement('div');
  row.className = 'production-row';
  row.innerHTML = `
    <input class="lhs" type="text" value="${lhs}" maxlength="8" placeholder="A" />
    <span class="arrow">→</span>
    <input class="rhs" type="text" value="${rhs}" placeholder="a b | c" />
    <button class="btn-remove" type="button" title="Remove">×</button>
  `;
  row.querySelector('.btn-remove').addEventListener('click', () => {
    if ($$('.production-row').length > 1) row.remove();
  });
  editor.appendChild(row);
}

function loadExample(key) {
  if (key === 'custom') return;
  const ex = EXAMPLES[key];
  renderGrammarEditor(ex.rules);
  $('#inputString').value = ex.defaultInput;
  grammar = buildGrammar(ex.start, ex.rules);
  $('#augmentedStart').textContent = `${grammar.augStart} → ${grammar.startSymbol}`;
}

// ===== UI: Item Sets =====
function renderItemSets(data) {
  const container = $('#itemSets');
  container.innerHTML = '';
  $('#stateCount').textContent = `${data.states.length} states`;

  data.states.forEach((state, i) => {
    const trans = data.transitions.filter((t) => t.from === i);
    const card = document.createElement('div');
    card.className = 'state-card';

    const itemsHtml = [...state].map((key) => {
      const { prodIndex, dot } = parseItemKey(key);
      const prod = grammar.productions[prodIndex];
      const complete = dot >= prod.rhs.length;
      const text = getItemDisplay(grammar, prodIndex, dot);
      const highlighted = text.replace('•', '<span class="dot-marker">•</span>');
      return `<div class="lr-item ${complete ? 'complete' : ''}">${highlighted}</div>`;
    }).join('');

    const transHtml = trans.map((t) =>
      `<span class="trans-chip">${t.symbol} → I${t.to}</span>`
    ).join('');

    card.innerHTML = `
      <div class="state-card__header">State <span>I${i}</span></div>
      <div class="state-card__items">${itemsHtml}</div>
      ${transHtml ? `<div class="state-card__transitions">${transHtml}</div>` : ''}
    `;
    container.appendChild(card);
  });
}

// ===== UI: Tables =====
function renderTables(data) {
  const terms = [...grammar.terminals, '$'];
  const nts = grammar.nonTerminals.filter((n) => n !== grammar.augStart);

  // ACTION table
  let actionHtml = '<table class="parse-table"><thead><tr><th>State</th>';
  terms.forEach((t) => { actionHtml += `<th>${t}</th>`; });
  actionHtml += '</tr></thead><tbody>';

  for (let i = 0; i < data.states.length; i++) {
    actionHtml += `<tr><td>${i}</td>`;
    for (const t of terms) {
      const val = data.action[i][t];
      let cls = '';
      if (val) {
        if (val.startsWith('s')) cls = 'cell-shift';
        else if (val.startsWith('r')) cls = 'cell-reduce';
        else if (val === 'acc') cls = 'cell-accept';
      }
      const isConflict = val && val.includes('/');
      actionHtml += `<td class="${isConflict ? 'cell-conflict' : cls}">${val || ''}</td>`;
    }
    actionHtml += '</tr>';
  }
  actionHtml += '</tbody></table>';
  $('#actionTableWrap').innerHTML = actionHtml;

  // GOTO table
  let gotoHtml = '<table class="parse-table"><thead><tr><th>State</th>';
  nts.forEach((n) => { gotoHtml += `<th>${n}</th>`; });
  gotoHtml += '</tr></thead><tbody>';

  for (let i = 0; i < data.states.length; i++) {
    gotoHtml += `<tr><td>${i}</td>`;
    for (const n of nts) {
      const val = data.goto[i][n];
      gotoHtml += `<td class="${val !== undefined ? 'cell-goto' : ''}">${val !== undefined ? val : ''}</td>`;
    }
    gotoHtml += '</tr>';
  }
  gotoHtml += '</tbody></table>';
  $('#gotoTableWrap').innerHTML = gotoHtml;

  const banner = $('#conflictBanner');
  if (data.conflicts.length > 0) {
    banner.classList.remove('hidden');
    banner.textContent = `⚠ ${data.conflicts.length} conflict(s) — grammar is not LR(0). ${data.conflicts[0]}`;
  } else {
    banner.classList.add('hidden');
  }
}

// ===== Parser Simulation =====
function initParseSession(inputStr) {
  const tokens = inputStr.trim().split(/\s+/).filter(Boolean);
  tokens.push('$');

  return {
    stack: [0],
    symbols: ['$'],
    input: tokens,
    inputIndex: 0,
    steps: [],
    done: false,
    success: false,
    stepNum: 0,
  };
}

function getCurrentState(session) {
  return session.stack[session.stack.length - 1];
}

function cloneSession(s) {
  return {
    stack: [...s.stack],
    symbols: [...s.symbols],
    input: [...s.input],
    inputIndex: s.inputIndex,
    steps: [...s.steps],
    done: s.done,
    success: s.success,
    stepNum: s.stepNum,
  };
}

function parseStep(session) {
  if (session.done) return null;

  const state = getCurrentState(session);
  const lookahead = session.input[session.inputIndex];
  const act = lrData.action[state]?.[lookahead];

  const snap = cloneSession(session);
  snap.stepNum = session.stepNum + 1;

  if (!act) {
    session.done = true;
    session.success = false;
    session.steps.push({
      type: 'error',
      step: snap.stepNum,
      message: `No action for state ${state} on '${lookahead}'`,
      stack: [...session.stack],
      symbols: [...session.symbols],
      inputIndex: session.inputIndex,
      input: [...session.input],
    });
    return session.steps[session.steps.length - 1];
  }

  if (act.startsWith('s')) {
    const nextState = parseInt(act.slice(1), 10);
    session.stack.push(nextState);
    session.symbols.push(lookahead);
    session.inputIndex++;
    session.steps.push({
      type: 'shift',
      step: snap.stepNum,
      message: `Shift '${lookahead}' → push state ${nextState}`,
      stack: [...session.stack],
      symbols: [...session.symbols],
      inputIndex: session.inputIndex,
      input: [...session.input],
      detail: `ACTION[${state}, ${lookahead}] = ${act}`,
    });
  } else if (act.startsWith('r')) {
    const prodIndex = parseInt(act.slice(1), 10);
    const prod = grammar.productions[prodIndex];
    const popCount = prod.rhs[0] === 'ε' ? 0 : prod.rhs.length;

    for (let i = 0; i < popCount; i++) session.stack.pop();
    for (let i = 0; i < popCount; i++) session.symbols.pop();

    const top = getCurrentState(session);
    const gotoState = lrData.goto[top]?.[prod.lhs];

    if (gotoState === undefined) {
      session.done = true;
      session.success = false;
      session.steps.push({
        type: 'error',
        step: snap.stepNum,
        message: `GOTO[${top}, ${prod.lhs}] undefined after reduce`,
        stack: [...session.stack],
        symbols: [...session.symbols],
        inputIndex: session.inputIndex,
        input: [...session.input],
      });
      return session.steps[session.steps.length - 1];
    }

    session.stack.push(gotoState);
    session.symbols.push(prod.lhs);
    session.steps.push({
      type: 'reduce',
      step: snap.stepNum,
      message: `Reduce by ${prod.display}`,
      stack: [...session.stack],
      symbols: [...session.symbols],
      inputIndex: session.inputIndex,
      input: [...session.input],
      detail: `Pop ${popCount}, GOTO[${top}, ${prod.lhs}] = ${gotoState}`,
    });
  } else if (act === 'acc') {
    session.done = true;
    session.success = true;
    session.steps.push({
      type: 'accept',
      step: snap.stepNum,
      message: 'Accept — input string is valid!',
      stack: [...session.stack],
      symbols: [...session.symbols],
      inputIndex: session.inputIndex,
      input: [...session.input],
    });
  }

  session.stepNum++;
  return session.steps[session.steps.length - 1];
}

function renderParseUI(session, currentStepIndex = -1) {
  const stackEl = $('#stackViz');
  stackEl.innerHTML = '';

  if (!session || session.steps.length === 0) {
    stackEl.innerHTML = '<div class="stack-placeholder">Press "Start Parsing" or "Next Step"</div>';
  } else {
    const step = session.steps[currentStepIndex >= 0 ? currentStepIndex : session.steps.length - 1];
    const displayStack = step.symbols.slice(1).map((sym, i) => {
      const stateNum = step.stack[i + 1];
      return { sym, stateNum };
    });
    displayStack.reverse().forEach(({ sym, stateNum }) => {
      const frame = document.createElement('div');
      frame.className = 'stack-frame';
      frame.innerHTML = `<span class="state-num">${stateNum}</span> <span class="sym">${sym}</span>`;
      stackEl.appendChild(frame);
    });
    const bottom = document.createElement('div');
    bottom.className = 'stack-frame';
    bottom.innerHTML = `<span class="state-num">${step.stack[0]}</span> <span class="sym">$</span>`;
    stackEl.appendChild(bottom);
  }

  const inputEl = $('#inputViz');
  inputEl.innerHTML = '';
  const tokens = session ? session.input : ($('#inputString').value.trim().split(/\s+/).filter(Boolean).concat(['$']));
  const idx = session ? (session.steps.length > 0
    ? session.steps[currentStepIndex >= 0 ? currentStepIndex : session.steps.length - 1].inputIndex
    : 0) : 0;

  tokens.forEach((tok, i) => {
    const span = document.createElement('span');
    span.className = 'token';
    if (tok === '$') { span.classList.add('eof'); span.textContent = '$'; }
    else span.textContent = tok;
    if (i < idx) span.classList.add('consumed');
    if (i === idx && session && !session.done) span.classList.add('current');
    inputEl.appendChild(span);
  });

  const traceEl = $('#traceLog');
  if (!session || session.steps.length === 0) {
    traceEl.innerHTML = '<p class="trace-placeholder">Parsing steps will be logged here…</p>';
  } else {
    traceEl.innerHTML = '';
    session.steps.forEach((step, i) => {
      const entry = document.createElement('div');
      entry.className = `trace-entry ${step.type}${i === currentStepIndex ? ' active' : ''}`;
      entry.innerHTML = `
        <div class="trace-entry__step">Step ${step.step}</div>
        <div class="trace-entry__action">${step.type.toUpperCase()}</div>
        <div>${step.message}</div>
        ${step.detail ? `<div class="trace-entry__detail">${step.detail}</div>` : ''}
      `;
      traceEl.appendChild(entry);
    });
    traceEl.scrollTop = traceEl.scrollHeight;
  }

  const statusEl = $('#parseStatus');
  const statusText = $('#parseStatusText');
  statusEl.className = 'parse-status';

  if (!session) {
    statusText.textContent = 'Ready — build tables and enter an input string';
  } else if (session.done && session.success) {
    statusEl.classList.add('success');
    statusText.textContent = '✓ Parse successful — string belongs to the language!';
  } else if (session.done && !session.success) {
    statusEl.classList.add('error');
    statusText.textContent = '✗ Parse error — string rejected or grammar has conflicts';
  } else {
    statusEl.classList.add('running');
    statusText.textContent = `Parsing… step ${session.stepNum} (lookahead: ${session.input[session.inputIndex] || '$'})`;
  }

  $('#stepCounter').textContent = `Step ${session ? session.stepNum : 0}`;
}

// ===== Navigation =====
function switchPanel(step) {
  $$('.panel').forEach((p) => p.classList.remove('active'));
  $$('.step-pill').forEach((p) => p.classList.remove('active'));
  $(`#panel-${['grammar', 'items', 'tables', 'simulate'][step - 1]}`).classList.add('active');
  $(`.step-pill[data-step="${step}"]`).classList.add('active');
}

// ===== Event Handlers =====
function handleBuild() {
  try {
    grammar = parseGrammarFromUI();
    $('#augmentedStart').textContent = `${grammar.augStart} → ${grammar.startSymbol}`;
    lrData = buildLR0(grammar);

    renderItemSets(lrData);
    renderTables(lrData);

    parseSession = null;
    stopAuto();
    renderParseUI(null);
    $('#btnParse').disabled = false;
    $('#btnStep').disabled = true;
    $('#btnAuto').disabled = true;
    $('#btnReset').disabled = true;

    switchPanel(2);

    if (lrData.conflicts.length > 0) {
      setTimeout(() => {
        alert(
          `This grammar has ${lrData.conflicts.length} LR(0) conflict(s).\n\n` +
          `${lrData.conflicts.slice(0, 3).join('\n')}\n\n` +
          'Parsing may fail. Try a different grammar or use SLR/LALR for conflict resolution.'
        );
      }, 300);
    }
  } catch (e) {
    alert('Grammar error: ' + e.message);
  }
}

function handleStartParse() {
  if (!lrData) { alert('Build the LR(0) automaton first.'); return; }
  stopAuto();
  const input = $('#inputString').value;
  parseSession = initParseSession(input);
  renderParseUI(parseSession);
  $('#btnStep').disabled = false;
  $('#btnAuto').disabled = false;
  $('#btnReset').disabled = false;
  switchPanel(4);
}

function handleStep() {
  if (!parseSession || parseSession.done) return;
  parseStep(parseSession);
  renderParseUI(parseSession);
  if (parseSession.done) {
    $('#btnStep').disabled = true;
    stopAuto();
  }
}

function handleAuto() {
  if (!parseSession || parseSession.done) return;
  const btn = $('#btnAuto');
  if (autoTimer) {
    stopAuto();
    return;
  }
  btn.textContent = 'Pause ⏸';
  autoTimer = setInterval(() => {
    if (!parseSession || parseSession.done) { stopAuto(); return; }
    handleStep();
  }, 800);
}

function stopAuto() {
  if (autoTimer) { clearInterval(autoTimer); autoTimer = null; }
  $('#btnAuto').textContent = 'Auto ▶';
}

function handleReset() {
  stopAuto();
  if (!lrData) return;
  parseSession = initParseSession($('#inputString').value);
  renderParseUI(parseSession);
  $('#btnStep').disabled = false;
  $('#btnAuto').disabled = false;
}

// ===== Init =====
document.addEventListener('DOMContentLoaded', () => {
  loadExample('simple');

  $$('.step-pill').forEach((pill) => {
    pill.addEventListener('click', () => switchPanel(+pill.dataset.step));
  });

  $('#exampleSelect').addEventListener('change', (e) => loadExample(e.target.value));
  $('#btnAddProduction').addEventListener('click', () => addProductionRow());
  $('#btnBuild').addEventListener('click', handleBuild);
  $('#btnParse').addEventListener('click', handleStartParse);
  $('#btnStep').addEventListener('click', handleStep);
  $('#btnAuto').addEventListener('click', handleAuto);
  $('#btnReset').addEventListener('click', handleReset);

  $('#inputString').addEventListener('keydown', (e) => {
    if (e.key === 'Enter') handleStartParse();
  });
});
