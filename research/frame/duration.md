# One morning and a long summer

Can the card reader and the quantum memory start with exactly the
same limit and still pull apart? Under the [two tests](card_to_pair.md)
they do. Here is a small case you can check by counting.

Take 21 places with a one-in-four chance of flipping each place, each
morning, independently. Give the reader a quarter of an expected false
alarm in total and ask the pair to pass at least three quarters of the
time. A bad majority has chance

    q = sum over k from 11 to 21 of choose(21,k) 3^(21-k) / 4^21
      = 7061844859 / 1099511627776.

The reader lasts at most 38 mornings. Multiplying q by 39 takes the
expected count over a quarter. A zero card and a majority test attain
38. The pair can last at least 42 mornings. The code uses 20 wipes on
each of 41 evenings, 820 in all. Just the cases with an even number
of bad votes give a success probability greater than 79 percent.
[Exact arithmetic](../../tests/test_duration.py) sums them directly.
[Summer.reader and Summer.memory](Summer.lean) put that fraction
back into the two experiments. The first gives an if and only if
for every number of days. The second supplies a circuit and a
lower bound on its score. It leaves open how long the best
circuit lasts.

## One noise layer

The score of *any* one-day memory gives a reader. On a card that
starts at zero, read the changed positions. Ring with the probability
that the memory fails conditional on that row of sign flips. There is
one fixed probability per row, so this is an allowed randomized rule.
A substituted uniform card corresponds to a full phase wash, after
which local decoding has Bell score at most half. Thus the reader
detects at least half the substitutions. Its false alarm rate is
exactly the failure rate of the original memory.
[ProxyCard.copy](ProxyCard.lean) constructs that reader once.
For fixed encoding, repairs and decoding, the same rule works
for every flip probability.

The least possible rate is q, the majority tail on the largest odd
width that fits. The vote achieves at least 1−q for the pair with
zero resets. So 1−q is optimal. [FirstDay](FirstDay.lean) uses the
equivalent scalar comparison. Start with cap one in MaskBlock.one
and substitute CardExact.priceTag. This gives the converse for every
encoder and decoder at once. The forward direction is the construction
of ReaderMemory.supply at one round.

## Any sufficiently large odd width

Keep the same independent noise 0 < p < 1/2 and allowance
0 < A = 1/2−δ < 1/2. Every reader lasting r mornings must satisfy
rq ≤ A. Take the largest even T with Tq ≤ A+A²/2. At any odd
width with 0 < q ≤ A²/8 we have

    A+A²/4 ≤ Tq ≤ A+A²/2 < 1.

Indeed the next even number adds 2q and exceeds the upper bound.
The left inequality gives T ≥ (1+A/4)r. By the formula for even
parity, the voting code with (T−1)(n−1) resets scores at least

    (1+(1−2q)^T)/2 ≥ (1+(1−Tq)²)/2 ≥ 1−A.

For the first inequality use Bernoulli on half the rounds and
square the nonnegative result. The second uses Tq ≥ A and
Tq ≤ A+A²/2. The all-flipped row ensures q > 0. The majority
bound (2√(p(1−p)))^n tends to zero, proving the required eventual
condition. [Longer](Longer.lean) proves the finite statement.
[WideGap](WideGap.lean) supplies both tail conditions.

The factor is a guarantee. Optimal multi-round memory duration
may be greater. This result compares two different uses of time.
An alarm counts on every morning it sounds. Only the final
orientation of the pair is tested. Counting bad votes cumulatively
for the memory would throw away the effect being measured here.

## Replay

    (cd monograph/checks/lean && lake build ThieleBook.LastLayer)
    python3 research/frame/check_duration.py
    python3 -m pytest --strict-backends --require-passes -q tests/test_duration.py
