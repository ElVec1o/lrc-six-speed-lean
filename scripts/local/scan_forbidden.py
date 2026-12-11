#!/usr/bin/env python3
"""Search the git-tracked Lean files for sorry / native_decide / axiom outside comments (block comments, line comments, strings)."""
import re, sys, os
bad = []
for root, _, fs in os.walk(sys.argv[1]):
    for f in fs:
        if not f.endswith('.lean'): continue
        s = open(os.path.join(root, f), encoding='utf8').read()
        s = re.sub(r'/-.*?-/', '', s, flags=re.S); s = re.sub(r'--[^\n]*', '', s); s = re.sub(r'"(?:\\.|[^"\\])*"', '""', s)
        for m in re.finditer(r'\b(sorry|native_decide|axiom|unsafe|implemented_by|extern)\b', s):
            bad.append((os.path.join(root, f), m.group(1)))
print(len(bad), 'hits'); [print(b) for b in bad[:30]]
