/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:55:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedCurves
public import CatLib.FusionCategory.Frobenius.ChartFrobenius

/-! # Prime Frobenius on the colored power quotient

Coefficient Frobenius fixes the discriminant and permutes the roots
inside each color. It preserves the ordering subgroup, so its action
descends to the geometric quotient, independently of any comparison
with braids in characteristic zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {k L : Type} [Field k] [Field L]
variable [Finite k] {P : NormalExtension (Base w k)} {C : Constants P k}
    {t e : ℕ} [Fact t.Prime] [CharP k t]

open Polynomial in
omit [Finite k] in
theorem fixes_divisor (w : Fin n → I) :
    NormalExtension.coefficients (Coord w) k t (divisor w k) = divisor w k := by
  let f := NormalExtension.coefficients (Coord w) k t
  let g := product w (MvPolynomial.X (R := k))
  have e : g.map f = g := by
    unfold g
    rw [product_map]
    exact congrArg (product w) (funext fun i => MvPolynomial.map_X _ _)
  change f (resultant g (derivative g) n (n-1)) = _
  rw [← resultant_map_map,← derivative_map,e]
  rfl

namespace RootFrame

variable (Y : RootFrame P) (T : PrimeAction C t)

omit [Finite k] in
theorem on_roots :
    ∃ σ : Equiv.Perm (Fin n), w ∘ σ = w ∧ ∀ i, Y.root (σ i) = T.f (Y.root i) := by
  let j := algebraMap P.S (FractionRing P.S)
  let v := j.comp T.f
  have inj : Function.Injective (v ∘ Y.root) :=
    (IsFractionRing.injective _ _).comp (T.inj.comp Y.injective)
  have e : encode w (j ∘ Y.root) = encode w (v ∘ Y.root) := by
    rw [Y.encode_at,Y.encode_at]
    funext a
    apply congrArg j
    change algebraMap _ _ (X a) = T.f (algebraMap _ _ (X a))
    rw [T.base,NormalExtension.coefficients,map_X]
  obtain ⟨σ,u,h⟩ := (orbit w inj).mp e
  exact ⟨σ,u,fun i => IsFractionRing.injective P.S (FractionRing P.S) (congrFun h i)⟩

omit [Finite k] in
theorem shift_ordered (g : P.G) (h : g ∈ Y.perm.ker) : T.shift g ∈ Y.perm.ker := by
  obtain ⟨σ,_,e⟩ := Y.on_roots T
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro i
  apply Y.injective
  apply T.inj
  change T.f (Y.root (Y.perm (T.shift g) i)) = T.f (Y.root i)
  rw [Y.act,T.moves,← e,← Y.act,show Y.perm g = 1 from h]
  rfl

end RootFrame

abbrev colorExtension (w : Fin n → I) (k : Type) [Field k] :=
  generic (Base w k)

abbrev colorConstants (w : Fin n → I) (k : Type) [Field k] [Finite k] :=
  constants (algebraMap k (Base w k))

abbrev colorChart (w : Fin n → I) (k : Type) [Field k] [Finite k] :=
  OpenChart.full (colorConstants w k) (divisor w k)

abbrev colorGroup (Y : RootFrame (generic (Base w k))) (r : ℕ) :=
  (colorChart w k).quotient Y.perm.ker r

theorem configuration_action (Y : RootFrame (generic (Base w k))) (r : ℕ)
    (size : Nat.card k = t^e) (he : 0 < e) :
    ∃ φ : colorGroup Y r ≃ₜ* colorGroup Y r,
      Nonempty ((colorChart w k).Action Y.perm.ker r (frobeniusPower φ e)) := by
  obtain ⟨T⟩ := prime_action (Coord w) k t
  exact OpenChart.full_action T (divisor_ne_zero w k) (fixes_divisor w)
    (Y.shift_ordered T) size he r

end CatLib.Frobenius.External.Companion.ColoredCoordinates
