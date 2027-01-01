/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:32:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShrinkingInertia
public import CatLib.FusionCategory.Frobenius.GeometricLifts

/-! # Points above a specified direction of collision
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k K E U : Type} [Field k] [Field K] [Algebra k K] [Fintype E] [Field U]
    {a y : E → Kˣ} {L : IntermediateField k K} {n m : ℕ}
    {f : ∀ i, Flag k (values a) i n} {i : Choice E} {Z : Set E} {c : E → k}

/-- The ratios in one scale have nonzero residue. Ratios from the small
scale to the large scale have residue zero. -/
def leadingRatio (Z : Set E) (c : E → k) (d b : E) : k :=
  if d ∈ Z ∧ b ∉ Z then 0 else c d / c b

/-- Residue of the affine chart of ratios, including the choice of constants. -/
structure Center (a : E → Kˣ) (L : IntermediateField k K) (i : Choice E)
    (Z : Set E) (c : E → k) (j : k →+* U) (ψ : charts (weight a) L i →+* U) : Prop where
  nonzero : ∀ d, c d ≠ 0
  scalar : ∀ d : k, ∀ b : charts (weight a) L i, b.val = algebraMap k K d → ψ b = j d
  ratio : ∀ (s : Block E) (b : E), b ∈ s.val → ∀ z : charts (weight a) L i, z.val = (a (i s).val / a b).val →
    ψ z = j (leadingRatio Z c (i s).val b)

def FixesPoint (ψ : charts (weight a) L i →+* U) (g : Gal(K/(fieldOf k a))) : Prop :=
  ∀ b d : charts (weight a) L i, g b.val = d.val → ψ b = ψ d

def Above (L : IntermediateField k K) (i : Choice E) (Z : Set E) (c : E → k)
    (g : Gal(K/(fieldOf k a))) : Prop :=
  ∃ ψ : charts (weight a) L i →+* k, Center a L i Z c (RingHom.id k) ψ ∧ FixesPoint ψ g

theorem restrict_range {R : Type} [CommRing R] {t : R →+* U} {j : k →+* U}
    (le : t.range ≤ j.range) : ∃ u : R →+* k, j.comp u = t := by
  let e := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => j.injective (congrArg Subtype.val h),j.rangeRestrict_surjective⟩
  let r := t.codRestrict j.range fun x => le (RingHom.mem_range_self _ x)
  exact ⟨e.symm.toRingHom.comp r,RingHom.ext fun x =>
    congrArg Subtype.val (e.apply_symm_apply (r x))⟩

omit [Algebra k K] in
theorem integral_range [IsAlgClosed k] {D S : Subring K} (le : D ≤ S)
    (int : ∀ x ∈ S, IsIntegral D x) {ψ : S →+* U} {j : k →+* U}
    (t : ∀ x : S, x.val ∈ D → ψ x ∈ j.range) : ∃ u : S →+* k, j.comp u = ψ := by
  let _ := j.toAlgebra
  obtain ⟨v,e⟩ := restrict_range (t := ψ.comp (Subring.inclusion le)) (j := j) (by
    rintro _ ⟨x,rfl⟩
    exact t _ x.2)
  apply restrict_range
  rintro _ ⟨x,rfl⟩
  have a : (Subring.inclusion le).IsIntegralElem x :=
    RingHom.IsIntegralElem.of_map (g := S.subtype) Subtype.val_injective (int _ x.2)
  have b := a.map ψ
  rw [← e] at b
  have m : IsIntegral k (ψ x) := b.of_comp
  obtain ⟨y,q⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := integralClosure k U)).2 ⟨_,m⟩
  exact ⟨y,congrArg Subtype.val q⟩


variable {j : k →+* U} {ψ : charts (weight a) L i →+* U}

theorem on_base {T : Subring (charts (weight a) L i)}
    (scalar : ∀ b : charts (weight a) L i, ∀ d, b.val = algebraMap k K d → b ∈ T)
    (ratio : ∀ (s : Block E) (b : E), b ∈ s.val →
      ∀ z : charts (weight a) L i, z.val = (a (i s).val / a b).val → z ∈ T)
    (le : ring k (weight a) i ≤ charts (weight a) L i)
    (x : charts (weight a) L i) (m : x.val ∈ ring k (weight a) i) : x ∈ T := by
  have t : ring k (weight a) i ≤ T.map (charts (weight a) L i).subtype := by
    rw [ring,affine_eq] at le ⊢
    apply generates
    · intro d
      exact ⟨⟨_,le (base_scalar _ _ _ _)⟩,scalar _ d rfl,rfl⟩
    intro s b hb
    exact ⟨⟨_,le (chart _ _ i s b hb)⟩,ratio s b hb _ rfl,rfl⟩
  obtain ⟨b,hb,e⟩ := t m
  exact (show b = x from Subtype.ext e) ▸ hb

theorem Center.rational [IsAlgClosed k] (h : Center a L i Z c j ψ)
    (le : ring k (weight a) i ≤ charts (weight a) L i) :
    ∃ v : charts (weight a) L i →+* k, Center a L i Z c (RingHom.id k) v ∧ j.comp v = ψ := by
  obtain ⟨v,e⟩ := integral_range (j := j) (ψ := ψ) le (fun _ m => m.2)
    (on_base (T := j.range.comap ψ) (fun b d eq => ⟨d,(h.scalar d b eq).symm⟩)
      (fun s b hb z eq => ⟨_,(h.ratio s b hb z eq).symm⟩) le)
  refine ⟨v,⟨h.nonzero,fun d b eq => j.injective ?_,fun s b hb z eq => j.injective ?_⟩,e⟩
  · exact (DFunLike.congr_fun e b).trans (h.scalar d b eq)
  exact (DFunLike.congr_fun e z).trans (h.ratio s b hb z eq)


theorem Center.agree {θ : charts (weight a) L i →+* U}
    (h : Center a L i Z c j ψ) (w : Center a L i Z c j θ)
    (le : ring k (weight a) i ≤ charts (weight a) L i)
    (x : charts (weight a) L i) (m : x.val ∈ ring k (weight a) i) : ψ x = θ x :=
  on_base (T := ψ.eqLocus θ)
    (fun b d e => (h.scalar d b e).trans (w.scalar d b e).symm)
    (fun s b hb z e => (h.ratio s b hb z e).trans (w.ratio s b hb z e).symm) le x m

theorem Center.above [IsAlgClosed k] (v : Center a L i Z c j ψ)
    (le : ring k (weight a) i ≤ charts (weight a) L i)
    {t : Gal(K/(fieldOf k a))} (h : FixesPoint ψ t) :
    Above L i Z c t := by
  obtain ⟨θ,y,e⟩ := v.rational le
  refine ⟨θ,y,fun b d q => j.injective ?_⟩
  exact (DFunLike.congr_fun e b).trans ((h b d q).trans (DFunLike.congr_fun e d).symm)

variable [Algebra.IsAlgebraic (fieldOf k a) K]
    [Algebra (fieldOf k a) L] [IsScalarTower (fieldOf k a) L K]
    [FiniteDimensional (fieldOf k a) L] [IsGalois (fieldOf k a) L]
    [IsAlgClosed K] [IsAlgClosed k]
    {g h : Gal(K/(fieldOf k a))} (A : Layer m a y L f)

include A in
omit [IsAlgClosed k] in
theorem Layer.transitive {θ : charts (weight a) L i →+* U}
    (v : Center a L i Z c j ψ) (w : Center a L i Z c j θ) :
    ∃ t : Gal(K/(fieldOf k a)), ∀ z, θ ((A.stable i).action t z) = ψ z := by
  let R := charts (weight a) L i
  let H := (A.stable i).action.range
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  have : Finite H := A.finite i
  let _ := MulSemiringAction.compHom R H.subtype
  have e (z : R) (fix : ∀ t : H, t • z = z) : ψ z = θ z := by
    apply v.agree w (A.base i)
    apply A.fixed _ _ _ z.2
    exact fun t => congrArg Subtype.val (fix ((A.stable i).action.rangeRestrict t))
  have b (z : R) : IsLocallyConstant fun t : H => t • z :=
    IsLocallyConstant.of_discrete _
  obtain ⟨⟨_,t,rfl⟩,u⟩ := Affine.conjugate_lifts b ψ θ e
  exact ⟨t,u⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement
