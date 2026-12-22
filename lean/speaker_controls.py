"""Adversarial changes applied only to disposable copies, via replay.py --controls."""
EDITS = [
    ("Savings", "give a free repair without an idle request", "(free : idle A L)", "(free : True)"),
    ("Active", "leave some nested existential arguments unchecked", "∧ active r d\n  | .essence", "∧ True\n  | .essence"),
    ("Collect", "eliminate the witness of a true existential", "∃ t, t ∈ L ∧ r.present t ∧ eval r d t", "∃ t, t ∈ L ∧ r.present t ∧ ¬eval r d t"),
    ("Room", "permit a second bearer seat", "∧ t ≠ r.chosen ∧ B t", "∧ True ∧ B t"),
    ("Room", "reduce depth zero to a single person", "short 2 q := by", "short 1 q := by"),
    ("StartTwice", "remove a necessary seat", "short (min (e+3) (2^m+2)) q", "short (min (e+2) (2^m+2)) q"),
    ("SecondLook", "reuse the argument at depth three", "(a : withinDepth m 2 q) (o : active", "(a : withinDepth m 3 q) (o : active"),
    ("DepthUpper", "move the depth-two threshold", "| 2 => if h ≤ 2^m then", "| 2 => if h < 2^m then"),
    ("Early", "allow repeats inside both operations", "(h ≤ k+1 → r ≤ e+1)", "(h ≤ k+1 → r ≤ e)"),
    ("BearerCalls", "require the opposite at the bearer", "else Phrase.oppositeOf (.essence (either .bearer d))", "else Phrase.essence (either .bearer d)"),
    ("BearerCount", "count the bearer twice", "a + min a r + 1 ≤ N", "a + min a r + 2 ≤ N"),
    ("ExactDepth", "reduce the least uniform bound", "↔ allowance m e h k ≤ N", "↔ allowance m e h k ≤ N+1"),
    ("LastStep", "include equality in the strict gap", "↔ 2^m < h ∧ e+h <", "↔ 2^m ≤ h ∧ e+h <"),
    ("LastStep", "let four grow to five at depth two", "allowance 1 0 3 2 = 4", "allowance 1 0 3 2 = 5"),
    ("Steps", "make the second jump too early", "↔ 1 < 2^m ∧ 2 ≤ h", "↔ 1 < 2^m ∧ 1 ≤ h"),
    ("SpareMarks", "make every short rewrite pay the surcharge", "(z : e+1 < b)", "(z : True)"),
    ("BlindSpot", "allow one ordinary existential at depth two", "(y : exCost q ≤ 0)", "(y : exCost q ≤ 1)"),
    ("Together", "let all singleton cases through", "Phrase.oppositeOf (.existsNow (.oppositeOf (safeBlock m i j)))", "Phrase.existsNow (.oppositeOf (safeBlock m i j))"),
    ("Rewrite", "forgo the strict surcharge", "(1 ≤ e ∧ a+b < e+h)", "(1 ≤ e ∧ a+b ≤ e+h)"),
    ("NoExtraMarks", "turn old marks off", "if i < m then .atom i else .yes", "if i < m then .yes else .yes"),
    ("WhoseRoom", "preserve the original speaker", "synonymous (.existsNow (requireAll m p b a)) (.existsNow (census m t b (a+1)))", "synonymous (requireAll m p b a) (census m t b (a+1))"),
    ("ChairPrice", "remove the bearer cost", "b ≤ h ∧ a+1+b ≤ e+h", "b ≤ h ∧ a+b ≤ e+h"),
    ("Standing", "give the bearer an essence discount", "expressible y 0 4 2 ∧", "expressible y 0 3 2 ∧"),
    ("Speaker","let the name pick out everybody","(V i y w ↔ y = x)","(V i y w ↔ y = y)"),
    ("Speaker","erase a test from the named formula","essCost namedJo = 3","essCost namedJo = 2"),
    ("Speaker","raise the minimum above its witness","↔ 3 ≤ h := by","↔ 4 ≤ h := by")
]


def controls(codes, entries, read_module, check_output, build, root, env, version):
    count = 0
    for module, label, old, new in EDITS:
        raw = codes[module]
        if old == new or raw.count(old) != 1:
            raise ValueError('Bad control '+label)
        code = raw.replace(old, new)
        p = build('Probe', code, root, env)
        if not p.returncode or 'error:' not in p.stdout or 'unexpected token' in p.stdout or 'unknown module' in p.stdout:
            raise ValueError('Unconvincing failure or success '+label+'\n'+p.stdout[:1000])
        err = next(line.split('error:',1)[1].strip() for line in p.stdout.splitlines() if 'error:' in line)
        print('REJECT', module, label, '|', err[:82], flush=True)
        count += 1
    for old, new, label in [
        ('by decide', 'by sorry --', 'excluded marker'),
        ('#print axioms Cell.fourFive', '', 'missing or unexpected dependency report')]:
        try:
            read_module('LastStep', codes['LastStep'].replace(old, new), entries['LastStep'])
        except ValueError as e:
            if label not in str(e):
                raise
            print('REJECT', label)
            count += 1
        else:
            raise ValueError(label)
    code = codes['LastStep'].replace(':= by decide', ':= by cases Classical.em True <;> decide')
    read_module('LastStep', code, entries['LastStep'])
    p = build('Probe', code, root, env)
    if p.returncode or 'Classical.choice' not in p.stdout:
        raise ValueError('Choice insertion missed '+p.stdout[:500])
    try:
        check_output(p.stdout, entries['LastStep'], version)
    except ValueError as e:
        if 'dependency mismatch' not in str(e):
            raise
        count += 1
        print('REJECT unexpected use of Classical.choice')
    else:
        raise ValueError('Choice audit failed')
    print('Rejected', count, 'altered copies.')
