# Equality in Atanassov’s totient–psi–divisor-sum product bound

## Original statement

For every natural number n ≥ 2, the product of Euler’s totient ϕ(n), Dedekind’s ψ(n), and the positive-divisor sum σ(n) equals n³+n²−n−1 if and only if n is prime.

## Source or original work

Krassimir T. Atanassov examines the equality cases in his proof of the main theorem on pages 23–24 of this 2013 paper.

## Definitions and assumptions

n is a natural number with n ≥ 2. The divisor sum includes both 1 and n. All three arithmetic functions take their usual positive-integer values.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Note on ϕ, ψ and σ-functions. Part 6

https://nntdm.net/papers/nntdm-19/NNTDM-19-1-22-24.pdf

File SHA-256: 519f3cecbd379bd288dcc3423db4cb3068c6e1d74ef5238cb8eb5b04923b351b

pp. 23–24, proof of (1), prime equality and strict composite cases

Proof. Let the natural number n be a prime. Then
ϕ(n)ψ(n)σ(n) = (n − 1)(n + 1)² = n³ + n² − n − 1
[…]
In the first case, n = pq for two distinct primes p and q. Let p > q. Then
[…]
> (pq)³ + (pq)² − pq − 1 = n³ + n² − n − 1
[…]
In the second case, n = p² for a prime number p. Then
[…]
> p⁶ + p⁴ − p² − 1 = n³ + n² − n − 1,
[…]
= p³ + 5p² − 7p − 8 > 0
[…]
≥ 11p³ − 16p² + 4p + 1 > 0
