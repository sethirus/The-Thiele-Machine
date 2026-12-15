# Which bill changes? Claim 42

Checked 15 December 2026. The historical claim is about a mechanism a
writer could use. The comparison with the book's counter is an interpretation.

* The authors' [instructions for GasToken](https://github.com/projectchicago/gastoken.io/blob/b9ff2f28338354acc1081c71fe7eaa663007f8b0/index.html#L222-L238)
  describe minting at low prices and freeing at high prices. Use GST1, the
  storage version. GST2 uses a different mechanism.
* The [GST1 contract](https://github.com/projectchicago/gastoken/blob/da37d16390f3b91ebbb7d8e7744f4bdd16b3d16a/contract/GST1.sol#L97-L166)
  writes a one into each new slot when minting and a zero into a previously
  occupied slot when freeing. The holder spends tokens to do this.
* [EIP-3529](https://github.com/ethereum/EIPs/blob/4dd743554f61b153d43112104d1d2df3217e9083/EIPS/eip-3529.md#L19-L51)
  records the old incentive and the change. Consider a slot already nonzero
  at the start of a later transaction, cleared once, with no other refunds.
  Under the old schedule the refund is the smaller of 15,000 and half the
  gross gas, rounded down. Under the replacement schedule the two limits
  are 4,800 and one fifth. On 60,000 gross gas that leaves 45,000 and
  55,200 respectively. The earlier minting transaction is still paid for.
  Keeping gross gas fixed isolates the refund term. This comparison
  establishes neither guaranteed savings nor actual trading volume.

Run `python research/frame/check_refunds.py --online` to verify the full
upstream SHA-256 digests and located excerpts with GitHub CLI. The offline
check verifies source references, refund arithmetic at both cap boundaries
and the separate Chapter 11 counter examples. It cannot refetch the sources.
