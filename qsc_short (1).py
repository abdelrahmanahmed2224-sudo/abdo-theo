"""Quick Subset Construction, compact version. Dusi & Lamperti,
"Fixing Nondeterminism in Large Discrete-Event Knowledge", Procedia Computer
Science 192 (2021) 407-416. Repair a copy of the NFA instead of rebuilding."""
EPS = ""

class NFA:
    def __init__(self, n, start, finals, trans):
        self.n, self.start, self.finals, self.trans = n, start, set(finals), trans
    def targets(self, s, a): return self.trans.get((s, a), set())
    def labels(self, s): return {a for (t, a) in self.trans if t == s}
    def close(self, states):
        out, stack = set(states), list(states)
        while stack:
            for t in self.targets(stack.pop(), EPS):
                if t not in out: out.add(t); stack.append(t)
        return frozenset(out)
    def move(self, states, a):
        return self.close({t for s in states for t in self.targets(s, a)})

def subset_construction(nfa):
    """Algorithm 1: build the DFA from scratch, one subset at a time."""
    ext, trans, stack = {0: nfa.close({nfa.start})}, {}, [0]
    while stack:
        d = stack.pop()
        for a in {a for s in ext[d] for a in nfa.labels(s) if a != EPS}:
            m = nfa.move(ext[d], a)
            if m not in ext.values():
                ext[len(ext)] = m; stack.append(len(ext) - 1)
            trans[(d, a)] = next(k for k, v in ext.items() if v == m)
    return ext, trans, 0, {d for d, e in ext.items() if e & nfa.finals}
def quick_subset_construction(nfa):
    """Algorithm 2, lines 1-30: repair the singularities of a copy of the NFA."""
    ext = {s: frozenset({s}) for s in range(nfa.n)}
    tr = {(s, a): set(t) for (s, a), t in nfa.trans.items()}
    start, counter, sing = nfa.start, nfa.n, set()
    def out(d): return {(a, t) for (s, a), ts in tr.items() if s == d for t in ts}
    def into(d): return {(s, a) for (s, a), ts in tr.items() if d in ts}
    def add(d, a, t): tr.setdefault((d, a), set()).add(t)
    def drop(d, a, t):
        tr[(d, a)].discard(t)
        if not tr[(d, a)]: del tr[(d, a)]
    def new(e):
        nonlocal counter
        ext[counter] = frozenset(e); counter += 1
        return counter - 1
    def mark(d):
        for s in ext[d]:
            for a in nfa.labels(s):
                if a != EPS: sing.add((d, a))
    def dist():
        ds, frontier = {start: 0}, [start]
        while frontier:
            step = []
            for d in frontier:
                for _, t in out(d):
                    if t not in ds: ds[t] = ds[d] + 1; step.append(t)
            frontier = step
        return ds
    def safe(d, sd, sl, ds):                       # Definition 1
        return d == start or any((s, a) != (sd, sl) and ds.get(s, 1e9) <= ds.get(sd, 1e9)
                                 for (s, a) in into(d))
    def valid(d): return d in ext and nfa.close(ext[d]) == ext[d]
    def prune(u):
        ext.pop(u, None)
        for (s, a), ts in list(tr.items()):
            if s == u: del tr[(s, a)]
            else:
                ts.discard(u)
                if not ts: del tr[(s, a)]
        sing.difference_update({p for p in list(sing) if p[0] == u})
    def reroute(dst, unsafe):                      # lines 5-6 and 23-24
        for u in unsafe:
            for a, t in out(u):
                if a != EPS and t not in unsafe and valid(t):
                    add(dst, a, t); sing.add((dst, a))
    def cut(unsafe):                               # lines 7-8 and 25-26
        for s in [s for s in ext if s not in unsafe]:
            for a, t in list(out(s)):
                if t in unsafe:
                    drop(s, a, t)
                    if a != EPS: sing.add((s, a))
    if nfa.targets(start, EPS):                    # marking rule 1
        sing.add((start, EPS))
    for (s, a), ts in nfa.trans.items():           # marking rules 2 and 3
        if a != EPS and (len(ts) > 1 or any(nfa.targets(t, EPS) for t in ts)):
            sing.add((s, a))
    if (start, EPS) in sing:                       # scenario S0, lines 1-10
        clos, stack = {start}, [start]
        while stack:
            for t in tr.get((stack.pop(), EPS), set()):
                if t not in clos: clos.add(t); stack.append(t)
        merged, ds = set().union(*[ext[d] for d in clos]), dist()
        unsafe = {d for d in clos if not safe(d, start, EPS, ds)}
        ext[start] = frozenset(merged); mark(start)
        for t in list(tr.get((start, EPS), set())):
            drop(start, EPS, t)
        reroute(start, unsafe); cut(unsafe)
        for u in unsafe: prune(u)
        sing.discard((start, EPS))
    guard = 0
    while sing:                                    # lines 11-30
        guard += 1
        if guard > 5000:
            break
        ds = dist()
        d, a = min(sing, key=lambda x: (ds.get(x[0], 1e9), x[0], (0, "") if x[1] == EPS else (1, x[1])))
        sing.discard((d, a))
        if d not in ext:
            continue
        m = nfa.move(ext[d], a)
        if not tr.get((d, a)):                     # scenario S1, lines 13-18
            same = next((k for k, v in ext.items() if v == m), None)
            if same is None:
                same = new(m); mark(same)
            add(d, a, same)
            continue
        if len(tr[(d, a)]) < 2 and all(ext[t] == m and not tr.get((t, EPS)) for t in tr[(d, a)]):
            continue
        d2 = new(m); add(d, a, d2)                 # scenario S2, lines 19-29
        ds = dist()
        unsafe = {t for t in tr[(d, a)] if t not in (d, d2) and not safe(t, d, a, ds)}
        mark(d2)
        for t in list(tr[(d, a)]):
            if t != d2:
                drop(d, a, t)
        reroute(d2, unsafe); cut(unsafe)
        for u in unsafe: prune(u)
        twin = next((k for k, v in ext.items() if k != d2 and v == ext.get(d2)), None)
        if twin is not None:                       # line 29: merge equal extensions
            for b, t in list(out(d2)):
                if t != d2:
                    add(twin, b, t)
            for s, b in list(into(d2)):
                drop(s, b, d2); add(s, b, twin)
            for p in [p for p in list(sing) if p[0] == d2]:
                sing.discard(p); sing.add((twin, p[1]))
            prune(d2); mark(twin)
    reach, stack = {start}, [start]                # keep only reachable states
    while stack:
        for _, t in out(stack.pop()):
            if t not in reach: reach.add(t); stack.append(t)
    ext = {d: e for d, e in ext.items() if d in reach}
    tr = {(d, a): {t for t in ts if t in ext} for (d, a), ts in tr.items() if d in ext}
    tr = {k: v for k, v in tr.items() if v}
    return ext, {k: next(iter(v)) for k, v in tr.items()}, start, {d for d, e in ext.items() if e & nfa.finals}

if __name__ == "__main__":
    nfa = NFA(3, 0, [2], {(0, "a"): {0, 1}, (1, "b"): {2}})
    print("subset construction:", {d: sorted(e) for d, e in subset_construction(nfa)[0].items()})
    print("quick subset construction:", {d: sorted(e) for d, e in quick_subset_construction(nfa)[0].items()})
