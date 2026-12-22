# Uniform joint statistics from four and thirteen outcome rank-one measurements

## Original statement

For the perfect difference set modulo thirteen given by zero, one, three and nine, the twelve ordered nonzero differences are exactly the twelve nonzero residues and occur once each. The four computational-basis projectors and the thirteen Fourier effects formed from this set are extremal POVMs with linearly independent effects. Their vectors and measurements have the stated normalization, and their effects are positive multiples of rank-one projectors. Alice’s symmetric outer products are independent and Bob’s are linearly dependent. For the two Bell pairs in the reference state they give exactly uniform statistics on fifty-two outcomes, with probability one over fifty-two for each pair. The outcome counts sum to seventeen. The associated ideal joint min-entropy is log2 52, equal to two plus the base-two logarithm of thirteen.

## Source or original work

Barnik Bhaumik, Abhijith S, Anil Shaji, Debashis Saha, Self-testing all two-qubit Pauli observables from fully nonlocal correlations, with applications to randomness and entanglement certification, arXiv:2612.30208v1 (December 18, 2026). Pages 22–23, Appendix G, Equations G1 through G5 and the final paragraphs.

## Definitions and assumptions

The local dimension is four. Alice uses computational-basis rank-one projectors. Bob uses the normalized four-component Fourier vectors with the specified exponents and thirteenth primitive root of unity, with each Hermitian outer product weighted by four over thirteen. Joint probabilities use the transpose trace identity for two Bell pairs.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Appendix G. Global randomness construction

https://arxiv.org/pdf/2612.30208v1

Paper 6b29e72fc055d8e48efa9218 / 11 / global-randomness-example

SHA-256: b6700f98594ac4de0658d7f5049e9fe4c9ac5e0fa25c85de978f1338c861e17c

Pages 22–23, Appendix G, Equations G1 through G5 and the final paragraphs

Let (r1,r2,r3,r4) = (0,1,3,9), which is a (13,4,1) perfect difference set modulo 13. The families {na} and {mb} are extremal POVMs with linearly independent effects, they give exactly uniform statistics p(a,b) = 1/52, and they saturate NA + MB = 17. Each na ≥ 0 and mb ≥ 0 (positive multiples of rank-one projectors). The difference-set property means that the twelve nonzero differences rk − rl are exactly {1,...,12} mod 13, each occurring once, and d = 0 occurs on the diagonal. Alice’s is a rank-one projective measurement, hence extremal as well. Bob’s operators |χb⟩⟨χ∗b| are linearly dependent. They provide uniform statistics with over 52 joint outcomes, which provides log2 52 = 2 + log2 13 ≈ 5.70 bits.
