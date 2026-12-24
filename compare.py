"""Runs edge_sweep.py and path_list and compares their lines "six ...", number by number.

Usage:  python compare.py [--change] N [N ...]

For every N there are 2(2N-1) pairs (y,x) with six numbers each. With --change one number of the
first program is increased by 1 before the comparison, which must then fail.
The last line is PASS (exit status 0) or FAIL (exit status 1).
"""
import subprocess
import sys


def six_lines(command):
    done = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    return [line.split() for line in done.stdout.splitlines() if line.startswith("six ")]


ns = [a for a in sys.argv[1:] if a != "--change"]
if not ns:
    sys.exit(__doc__)
first = six_lines([sys.executable, "edge_sweep.py", "gp"] + ns)
second = six_lines(["go", "-C", "path_list", "run", "."] + ns)
if "--change" in sys.argv:
    name, number = first[0][-1].split(":")
    first[0][-1] = f"{name}:{int(number) + 1}"
expected = sum(2 * (2 * int(n) - 1) for n in ns)
different = [(a, b) for a, b in zip(first, second) if a != b]
for a, b in different:
    print("different:", " ".join(a), "|", " ".join(b))
print(f"pairs (y,x): {expected} expected, {len(first)} from edge_sweep.py, {len(second)} from path_list;",
      f"{len(different)} differ")
passed = not different and len(first) == len(second) == expected
print("PASS" if passed else "FAIL")
sys.exit(0 if passed else 1)
