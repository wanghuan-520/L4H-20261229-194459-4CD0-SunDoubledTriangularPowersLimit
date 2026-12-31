# Least modulus and collision lemmas for doubled triangular powers

For the frozen sequence $2c^{k(k-1)/2}$, the files establish three facts.

- The least separating modulus exists for every prefix and every admissible integer base $c\equiv\pm3\pmod8$. The proof uses a modulus exceeding the absolute difference of every pair.
- A separating modulus $m$ satisfies $m\ge n$. If $m$ is even, it satisfies $m\ge2n$. In the even case the $n$ undoubled powers occupy distinct residues modulo $m/2$.
- Write $d=m$ for odd $m$ and $d=m/2$ for even $m$, and suppose $d=uv$ with $\gcd(u,v)=1$. If $c$ is a unit modulo $u$ and both powers vanish modulo $v$, the doubled powers collide modulo $m$ exactly when their triangular exponents agree modulo the multiplicative order of that unit. Once $v$ divides one power, it divides all powers of greater exponent.

The split and vanishing hypotheses are inputs to these Lean lemmas. The choice of the split, uniform tail threshold, efficient-modulus classification, and asymptotic equivalence are treated in the existing written argument. The frozen limit remains open. [Written reduction](https://github.com/lean4human/L4H-20261229-194459-4CD0-SunDoubledTriangularPowersLimit/issues/2) · [Triangular collision formula and credit](https://github.com/lean4human/L4H-20261229-194459-4CCF-SunDoubledTriangularPowersPrime/issues/2)

For a direct check, take $c=3$ and $d=45=5\cdot9$. The unit order modulo 5 is 4. The pair of indices $(3,6)$ has exponents $(3,15)$ and collides modulo both 45 and 90. The doubled residues are respectively $(9,9)$ and $(54,54)$. The pair $(3,4)$ has exponents $(3,6)$ and gives distinct doubled residues $(9,18)$ and $(54,18)$ in these same two moduli.

## Replay

Use Lean 4.35.0 and the dependencies from `lean/targets.json` at base
`86c72b8d88efdd7cd7efbd992407a1dab9876c32`. In this directory, with the
pinned Mathlib on your Lean search path, run the following.

```sh
set -eu
export LEAN_PATH="$PWD:${LEAN_PATH-}"
lean --trust=0 -j 1 -DwarningAsError=true -o Target.olean ../../../lean/targets/proposition/Target.lean
for module in LeastExists ModulusLower OrderBridge; do
  lean --trust=0 -j 1 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
leanchecker OrderBridge
```

The frozen source SHA-256 is
`956278b3888852a649f387bf3a0387b79cf4b402e8c4088ad8a2779d67c33054`.
The local check used the pinned Mathlib artifacts and ran at trust zero,
with warnings treated as errors. The recorded axiom closure contains
only `propext`, `Classical.choice`, and `Quot.sound`.

Zhi-Wei Sun posed the problem. The earlier 4CCF work formalized the collision formula for triangular residues, building on Sun's power-of-two and prime cases. Issue 2 in 4CD0 supplied the written order and shared-factor reduction formalized in part here. The original formalization is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
