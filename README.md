# Revised Orr conjecture and a Hamming-code counterexample

The revised conjecture in §5 of Noah A. Rosenberg (2005), [A sharp minimum on the mean number of steps taken in adaptive walks](https://web.stanford.edu/group/rosenberglab/papers/adaptive.pdf), proposes the asymptotic lower bound $e-1$ for mean adaptive-walk length under identically distributed fitnesses, nonnegative correlation of adjacent fitnesses, and a proportion of local optima tending to zero. Rosenberg defines a class of fitness landscapes as a random field on the sequence space in §1. Fitnesses on adjacent vertices must differ in §2.

The construction is now fully formalized in [Solution.lean](Solution.lean). It satisfies these assumptions and has limiting mean greedy-walk length one. Positive adjacent-fitness correlation holds in the random-field ensemble at every positive length, and within every realized landscape of length at least 101. The latter property gives a second interpretation of the correlation hypothesis.

The file verifies `RevisedOrr.counterexample` and `RevisedOrr.revised_orr_false`. Its family index `n` corresponds to sequence length `n+1`, covering every positive length.

## Code and fitness function

For each $n\ge 1$, let $k=\lfloor\log_2(n+1)\rfloor$. Since $2^k-1\le n$, assign the $n$ coordinates to the nonzero vectors of $\mathbb F_2^k$ surjectively. Define $H_n:\mathbb F_2^n\to\mathbb F_2^k$ by sending each coordinate basis vector to its assigned vector. The map is surjective, so its kernel $C_n$ has proportion $p_n=2^{-k}$ in the hypercube. The code is independent because no coordinate basis vector maps to zero. Every vertex outside $C_n$ has a neighbor in $C_n$: its nonzero syndrome occurs among the columns, and flipping that coordinate cancels the syndrome.

Write $B_n(x)=x_1$ for the first bit, regarded as a real number. Choose an injective function $j_n:\mathbb F_2^n\to[0,1/(n+1))$ by assigning each genome a distinct rank from $0$ to $2^n-1$ and dividing by $2^n(n+1)$. Define

$$F_n(x)=B_n(x)+2\mathbf 1_{C_n}(x)+j_n(x).$$

All codewords have higher fitness than all noncodewords. Every codeword is a strict local optimum, and every noncodeword has a codeword neighbor. Adjacent fitnesses are distinct: if their integer parts differ they lie in disjoint unit intervals, and otherwise the injective jitter distinguishes them.

Consequently every greedy walk reaches a local optimum immediately if it starts on the code and in exactly one step otherwise. For uniform starting points the mean is $1-p_n\to 1$, and the proportion of local optima is $p_n\to 0$.

## Correlation and identical marginals

Let $(X,Y)$ be a uniformly oriented adjacent pair in the hypercube. Both marginals are uniform. The first bit has expectation $1/2$, variance $1/4$, and

$$\operatorname{Cov}(B_n(X),B_n(Y))=\frac14-\frac{1}{2n}.$$

Indeed the first bit remains unchanged unless the chosen coordinate is the first coordinate. Also, set $\delta_n=1/(n+1)$. Each coordinate has uniform marginal at the endpoints of the random edge. Since $F_n\ge B_n\ge0$ pointwise and $F_n\le B_n+2\mathbf{1}_{C_n}+\delta_n$, we have

$$\mathbb E[F_n(X)F_n(Y)]\ge\frac12-\frac{1}{2n},\qquad
\mathbb E[F_n(X)]=\mathbb E[F_n(Y)]\le\frac12+2p_n+\delta_n.$$

The definition of $k$ gives $p_n<2/(n+1)$. Thus for $n\ge101$ the marginal mean is at most $11/20$ and the expectation of the adjacent product is at least $49/100$. The covariance is at least $49/100-(11/20)^2>0$. The marginal variances are positive by the same calculation with $\mathbb E[F_n(X)^2]\ge\mathbb E[B_n(X)^2]=1/2$. This establishes positive spatial Pearson correlation within the landscape at all such lengths.


To impose identical marginal distributions on the random field, choose a uniform random translate $U_n\in\mathbb F_2^n$ and give vertex $x$ fitness $F_n(x+U_n)$. Every fixed vertex has the same distribution. Translation is a hypercube automorphism, so local-optimum counts, greedy-walk lengths, and the distribution of the fitnesses of a uniform adjacent pair are invariant under the translation.

For positive ensemble correlation at every finite length, independently add an offset $W_n$ taking values $0$ and $100$ with equal probabilities to every vertex's fitness. For each endpoint its fitness is at most $W_n+4$ and at least $W_n$, and is nonnegative. Therefore the endpoint means are at most $54$ and the mean of their product is at least $\mathbb E[W_n^2]=5000$. Their covariance is at least $5000-54^2>0$. The same bound establishes positive marginal variances. The argument applies to any two fixed genotypes as well as to uniform adjacent pairs. The offset leaves the local optima, walk lengths, and within-landscape correlation unchanged.

## Refutation and correspondence to the paper

For every length $n\ge1$ and every realized landscape, a gradient walk has mean length exactly $1-2^{-k}$, while the local-optimum fraction equals $2^{-k}$. These converge to one and zero respectively. Because $e>2$, fix $\varepsilon=(e-2)/2>0$. For every length, $1-2^{-k}< e-1-\varepsilon$. This contradicts the proposed eventual lower bound even if the existential choice of a sufficiently large $n$ is read literally.

Rosenberg's §1 describes a class of landscapes as a random field. A finite uniformly sampled field is a special case. Section 2 permits binary alphabets and one-mutation adjacency, requires nonnegative fitness and unequal neighboring fitness, and defines the gradient algorithm by maximizing fitness among neighbors. The Lean file verifies those requirements, including the adjacency relation, unique greedy choices, and termination at the first strict local optimum. Section 5's three hypotheses are the vanishing local-optimum fraction, identical marginal fitness distributions, and nonnegative adjacent-fitness correlation. The theorem `fitness_satisfies_hypotheses` checks all three, and `counterexample` gives the greedy paths and their limiting expected length. The exact finite-length violation is `uniform_violation`.

## Verification

The standalone Lean file uses Mathlib and Lean 4.36.0. It is machine-checked with strict warnings enabled:

```sh
lake --wfail build Solution
```

The kernel reports only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` for the two main theorems. The mathematical refutation therefore has a complete Lean certificate.

`Challenge.lean` independently declares the model and the two statements, and `comparator.json` selects both for independent verification.

The counterexample and its Lean formalization were developed by OpenAI Codex at Bo Cowgill’s direction.
