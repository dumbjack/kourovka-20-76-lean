# Kourovka Notebook Problem 20.76 — Lean 4 Formalization

> **Formalized by Gemini Neon**  
> **Author / Maintainer:** 洪浩淼 (Hong Haomiao) ([@dumbjack](https://github.com/dumbjack), `281856524+dumbjack@users.noreply.github.com`)

A complete, self-contained Lean 4 formalization of **K. Muliarchyk's (September 2026) counterexample** to **L. Pyber's Kourovka Notebook Problem 20.76**, proving the target theorem `Kourovka.«20.76».kourovka_20_76` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Kourovka/20_76.lean`).

## Problem Statement

Let $G$ be a finite $p$-group such that every abelian normal subgroup of $G$ has order at most $p^k$. Does it follow that every abelian subgroup of $G$ has order at most $p^{2k}$?

The answer is **no**:

```lean
theorem Kourovka.«20.76».kourovka_20_76 :
    ¬ (∀ (p : ℕ) (hp : p.Prime) (G : Type) (_ : Group G) (hg : IsPGroup p G) (_ : Finite G) (k : ℕ)
    (h : ∀ H : Subgroup G, H.Normal ∧ IsMulCommutative H → Nat.card H ≤ p ^ k),
    (∀ H : Subgroup G, IsMulCommutative H → Nat.card H ≤ p ^ (2 * k)))
```

## Proof Overview (Muliarchyk 2026, Proposition 6.1)

The formalization constructs an explicit finite $2$-group $G$ of order $2^{145}$ over $\mathbb{F}_2$ with parameters $r = 59$, $s = 13$, $d = 9$, $U = \mathbb{F}_2^{59}$, and $W_0 = \mathbb{F}_2^{13}$:

1. **Probabilistic existence of non-degenerate alternating forms (`exists_good_coeff`):**  
   By counting ordered bases of $9$-dimensional subspaces of $U$, the number of $9$-dimensional subspaces is at most $2^{531 - 72} = 2^{459}$. For any fixed $9$-dimensional subspace $X \subseteq U$, choosing $9$ pivot coordinates shows that vanishing of all $13$ alternating bilinear forms $S_h(u, v) = \sum_{p < q} c_{h,p,q}(u_p v_q + u_q v_p)$ on $X$ fixes $13 \binom{9}{2} = 468$ coefficient bits. Since $2^{459} < 2^{468}$, there exists a coefficient array $c$ with no common $9$-dimensional isotropic subspace.
2. **Semidirect product $G = T \rtimes \langle \sigma \rangle$ of order $2^{145}$ (`MuliT`, `MuliG`, `card_muliG`, `isPGroup_muliG`):**  
   Define $T = U \times U \times W_0 \times W_0$ ($|T| = 2^{144}$) with multiplication
   $$(u, v, z, w)(u', v', z', w') = (u + u',\, v + v',\, z + z' + A(u, v'),\, w + w' + A(v', u)),$$
   equipped with the involutive automorphism $\sigma(u, v, z, w) = (v, u, w + A(v, u), z + A(u, v))$, and form $G = T \rtimes \langle \sigma \rangle$.
3. **Abelian normal subgroup bound $|B| \le 2^{42}$ (`normal_abelian_le_T`, `card_normal_abelian_le`):**  
   Every abelian normal subgroup $B \trianglelefteq G$ satisfies $B \le T$ (otherwise commutators with $(u, 0, 0, 0)$ force $S \equiv 0$ on $U$). Its projection $L = \pi(B) \le U \times U$ is swap-invariant, and $X = \{u \in U : (u, u) \in L\}$ is common-isotropic, so $\dim X \le 8$. The linear map $(u, v) \mapsto u + v : L \to X$ has kernel isomorphic to $X$, giving $|L| \le |X|^2 \le 2^{16}$ and $|B| \le |L| \cdot |W_0|^2 \le 2^{42}$.
4. **Large abelian subgroup $|H| = 2^{85} > 2^{84}$ (`largeAbelianSubgroup`, `card_largeAbelianSubgroup`):**  
   The subgroup $H = \{((u, 0, z, w), \mathrm{false})\} \le G$ is abelian of order $2^{59 + 26} = 2^{85} > 2^{2 \cdot 42}$.

## Verification

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build:** `lake build Challenge Solution` — 0 errors, 0 warnings in `Solution.lean` (1,093 lines, ~9.0s), 0 `sorry`
- **Axioms:** `#print axioms Kourovka.«20.76».kourovka_20_76` uses only `[propext, Classical.choice, Quot.sound]`
- **Statement Equivalence:** `set_option pp.all true` diff between `Challenge` and `Solution` is **0 diff**

## References

- K. Muliarchyk, *Abelian subgroups of finite 2-groups: counterexamples to Problems 20.75 and 20.76*, September 2026 (Proposition 6.1).
- E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory. The Kourovka Notebook*, Problem 20.76 (L. Pyber).
- [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), `FormalConjectures/Kourovka/20_76.lean`.

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
