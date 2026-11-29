# Subgroup distortion and multiple context-free word problems

[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24646385.svg)](https://doi.org/10.5281/zenodo.24646385)
[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24646403.svg)](https://doi.org/10.5281/zenodo.24646403)

**Author:** FEI Guoxiang · ORCID: [`0009-0002-8510-5794`](https://orcid.org/0009-0002-8510-5794) · `gxfguoxiang@gmail.com`

A self-contained Lean 4 formalisation (core library only, zero Mathlib, zero external dependencies, zero `sorry`) accompanying the paper *Subgroup distortion and multiple context-free word problems* (companion to [`f2xz-not-mcfl`](https://github.com/feiguoxiang/f2xz-not-mcfl), preprint DOI [`10.5281/zenodo.24631490`](https://doi.org/10.5281/zenodo.24631490)).

It formally proves:
1. **Linear Projection Bound for MCFLs** (Theorem A): for every multiple context-free language $L \subseteq \Sigma^{\ast}$ and erasing projection $\pi : \Sigma^{\ast} \to \Delta^{\ast}$, there is a constant $C$ such that every $w \in L$ shares its projection with some $w' \in L$ of length at most $C(|\pi(w)| + 1)$.
2. **Undistorted Subgroups** (core argument of Theorem B, answering Question 8 of Gilman, Kropholler and Schleimer, 2018): if a finitely generated group has a multiple context-free word problem, every finitely generated subgroup is undistorted.
3. **Lamplighter Groups** (Theorem G): for every integer $p \ge 2$, the word problem of $C_p \wr \mathbb{Z}$ is not multiple context-free.

## Main formalised theorems

In [`MCFGroups/ProjBound.lean`](MCFGroups/ProjBound.lean), [`MCFGroups/Distortion.lean`](MCFGroups/Distortion.lean), and [`MCFGroups/LampMain.lean`](MCFGroups/LampMain.lean):

```lean
/-- Theorem A: Linear projection bound for multiple context-free languages. -/
theorem MCFGroups.projection_bound (G : MCFG N T) (Δ : T → Bool) :
    ∃ C : Nat, ∀ w : List T, G.Lang w →
      ∃ w' : List T, G.Lang w' ∧ w'.filter Δ = w.filter Δ ∧
        w'.length ≤ C * ((w.filter Δ).length + 1)

/-- Core of Theorem B: Linear distortion bound from the marked word-problem language. -/
theorem MCFGroups.undistorted {N X Y : Type} (Γ : Grp) (vx : X → Γ.carrier) (vy : Y → Γ.carrier)
    (G : MCFG N (Letter X Y))
    (hG : ∀ w, G.Lang w ↔
      ∃ (x : List X) (y : List Y), w = marked x y ∧
        Γ.mul (wordVal Γ vx x) (wordVal Γ vy y) = Γ.one) :
    ∃ C : Nat, ∀ (x : List X) (y : List Y),
      Γ.mul (wordVal Γ vx x) (wordVal Γ vy y) = Γ.one →
      ∃ y' : List Y, Γ.mul (wordVal Γ vx x) (wordVal Γ vy y') = Γ.one ∧
        y'.length ≤ C * (x.length + 2)

/-- Theorem G (word-level): WP(C_p ≀ ℤ) is not multiple context-free for any integer p ≥ 2. -/
theorem MCFGroups.Lamp.lamplighter_not_mcf (p : Nat) (hp : 2 ≤ p) :
    ¬ ∃ (N : Type) (G : MCFG N LSym), ∀ w, G.Lang w ↔ LampWP p w

/-- Theorem G (group-evaluation): equivalent formulation in the unrestricted wreath product. -/
theorem MCFGroups.Lamp.lamplighter_not_mcf' (p : Nat) (hp : 2 ≤ p) :
    ¬ ∃ (N : Type) (G : MCFG N LSym), ∀ w, G.Lang w ↔
      wordVal (lampGrp p (by omega)) (lampVal p (by omega)) w = (lampGrp p (by omega)).one
```

Here:
- `MCFG` ([`MCFGroups/MCFG.lean`](MCFGroups/MCFG.lean)) formalises non-erasing multiple context-free grammars (= LCFRS, Definition 2.1 of the paper). Equivalence with Seki et al.'s erasing MCFGs is formalised in [`f2xz-not-mcfl`](https://github.com/feiguoxiang/f2xz-not-mcfl).
- `#print axioms` reports only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Building and verifying

Requires Lean `v4.36.0` (installed automatically via [elan](https://github.com/leanprover/elan) from `lean-toolchain`):

```bash
lake build
```

Verify the final theorem statements and axiom footprints directly:

```bash
lake env lean --stdin <<'EOF'
import MCFGroups
#check @MCFGroups.projection_bound
#check @MCFGroups.undistorted
#check @MCFGroups.Lamp.lamplighter_not_mcf
#check @MCFGroups.Lamp.lamplighter_not_mcf'
#print axioms MCFGroups.projection_bound
#print axioms MCFGroups.undistorted
#print axioms MCFGroups.Lamp.lamplighter_not_mcf
#print axioms MCFGroups.Lamp.lamplighter_not_mcf'
EOF
```

## Structure

| File | Contents |
|---|---|
| `MCFGroups/MCFG.lean` | Non-erasing MCFG / LCFRS definitions (`MCFG`, `Yield`, `Lang`) |
| `MCFGroups/PBBasic.lean` | Skeletons, weights, non-empty component counts, and step lemmas |
| `MCFGroups/PBComb.lean` | Combinatorial bounds on fixed-weight chains |
| `MCFGroups/PBMain.lean` | Cost induction for the linear projection bound |
| `MCFGroups/ProjBound.lean` | Final statement of Theorem A (`projection_bound`) |
| `MCFGroups/Distortion.lean` | Group structure `Grp`, marked language, and core of Theorem B (`undistorted`) |
| `MCFGroups/LampDefs.lean` | Lamplighter alphabet `LSym`, `disp`, `lampFrom`, `LampWP`, shapes, exceptional positions |
| `MCFGroups/LampContext.lean` | Derivation contexts and intermediate-size derivation node (`exists_mid`) |
| `MCFGroups/LampWord.lean` | Witness words `wb`, prefix lamp formula, and difference formula (`diff_formula`) |
| `MCFGroups/LampCount.lean` | Vector/matrix counting, union bound, and exponential vs. polynomial separation |
| `MCFGroups/LampMix.lean` | Clean blocks, mixed-block existence (`mixed_block`), and injective bad-matrix bound (`bad_inj`) |
| `MCFGroups/LampGrammar.lean` | Bridge from MCFG derivation trees to the combinatorial core (`not_mcf_of_core`) |
| `MCFGroups/LampGroup.lean` | Explicit group instance `lampGrp` (unrestricted wreath product) and `lampWP_iff` |
| `MCFGroups/LampMain.lean` | Final statements of Theorem G (`lamplighter_not_mcf`, `lamplighter_not_mcf'`) |

## Paper

The accompanying paper is in [`paper/main.tex`](paper/main.tex) (compiled PDF: [`paper/main.pdf`](paper/main.pdf); Zenodo preprint DOI [`10.5281/zenodo.24646403`](https://doi.org/10.5281/zenodo.24646403)). Combining the projection bound, the theorem on $F_2 \times \mathbb{Z}$, and the lamplighter theorem, it also establishes complete classifications of multiple context-free word problems for Baumslag–Solitar groups $\mathrm{BS}(m,n)$, polycyclic-by-finite groups, metabelian and torsion-free finitely generated soluble groups, and closed orientable $3$-manifold groups, as well as local quasiconvexity for hyperbolic groups with multiple context-free word problem.

## License

MIT License (see [`LICENSE`](LICENSE)).
