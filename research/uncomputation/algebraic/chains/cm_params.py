import onebit, math
for j in (8, 12, 16, 20, 30):
    n = 2 ** j
    print(j, round(onebit.count_ops(2, n, 'aff') / n ** 2, 4), round(onebit.count_ops(3, n, 'mat') / n ** (2 + math.log2(3)), 4),
          round(onebit.count_ops(4, n, 'mat') / n ** 4, 4), round(onebit.count_ops(2, n, 'mat') / n ** 3, 4))
def is_pp(q):
    for p in range(2, q + 1):
        if q % p == 0:
            while q % p == 0: q //= p
            return q == 1
    return False
divs = lambda x: [d for d in range(1, x + 1) if x % d == 0]
print('k b | CM-compact tree: q m bits time-exp | word bits | CM direct: q m bits')
for k in range(2, 17):
    b = max(1, math.ceil(math.log2(k)))
    q, m = next((q, min(d for d in divs(q - 1) if d >= k + 1)) for q in range(max(k, 2), 500) if is_pp(q) and any(d >= k + 1 for d in divs(q - 1)))
    q2, m2 = next((q, min(d for d in divs(q - 1) if d >= k)) for q in range(max(k, 2), 500) if is_pp(q) and any(d >= k for d in divs(q - 1)))
    e = math.ceil(math.log2(q))
    print(k, b, '|', q, m, 3 * k * e + b, round(math.log2(2 * m), 3), '|', 3 * k * k + b, '|', q2, m2, 2 * math.ceil(math.log2(q2)))
