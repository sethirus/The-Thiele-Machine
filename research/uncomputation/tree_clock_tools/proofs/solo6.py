"""Prefix boards of least clean plays at height 6, from three searches (pbfs):
   T6 = pbfs 6 S root @goals   (goals: boards (Z, empty) with Z in the left subtree, then empty)
   A  = pbfs 5 S empty @goals5, B = pbfs 5 S+1 empty @goals5  (same Z on a height-5 tree)
A board (Z, empty) lies on a least clean play in S slots iff d_S(Z) + dist((Z,empty) -> root) = C(6,S).
Its gap d_S(Z) - d_{S+1}(Z) is then a lower bound for Delta(6,S) (prefix form of the solo lemma).
usage: python3 solo6.py T6.out A.out B.out"""
import sys, re
def read(fn):
    d = {}
    for line in open(fn):
        m = re.search(r"to (\S+) dist=(\d+)", line)
        if m: d[m.group(1)] = int(m.group(2))
    return d
t6, a, b = read(sys.argv[1]), read(sys.argv[2]), read(sys.argv[3])
C = t6["empty"]
def strip(z): return ",".join(("*" if x == "L" else x[1:]) for x in z.split(","))
on = []
for z, dz in t6.items():
    if z == "empty": continue
    z5 = strip(z)
    if z5 in a and a[z5] + dz == C:
        on.append((a[z5] - b.get(z5, 10**9), z5, a[z5], dz))
on.sort(reverse=True)
print("C(6,S) =", C, "; boards (Z, empty) with |Z| <= 4 on least clean plays:", len(on))
for g, z, da, dz in on[:15]:
    print("  Z = %-28s d_S(Z) = %4d  rest = %4d  gap = %d" % (z, da, dz, g))
print("SOLO (Z = child alone):", "yes" if any(z == "*" for _, z, _, _ in on) else "no")
