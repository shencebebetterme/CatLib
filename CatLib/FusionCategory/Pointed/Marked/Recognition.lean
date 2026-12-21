/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:16:36 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Metric
public import CatLib.FusionCategory.Pointed.TrivialFormFiber

/-! # Recognizing a metric quotient by its dimension and its self-crossing scalars -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]

def raw (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [BraidedFusionCategory k C] (x : (Skeleton C)ˣ) : kˣ := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact PointedBraiding.self (split_of_isAlgClosed C k) x

theorem raw_map (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided] (x : (Skeleton C)ˣ) :
    raw k D (Units.map (Skeleton.monoidHom F) x) = raw k C x := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let y := Units.map (Skeleton.monoidHom F) x
  let e : F.obj (rep x) ≅ rep y := (fromSkeletonToSkeletonIso _).symm
  have b := self_spec_of_iso (split_of_isAlgClosed D k) e
  have t := ((invertible x).map F)
  let := (t.tensor t).simple
  have ne : 𝟙 (F.obj (rep x) ⊗ F.obj (rep x)) ≠ 0 :=
    fun z => Simple.not_isZero _ ((Limits.IsZero.iff_id_eq_zero _).mpr z)
  apply Units.ext
  apply smul_left_injective k ne
  refine b.symm.trans ?_
  apply (cancel_mono (Functor.LaxMonoidal.μ F (rep x) (rep x))).mp
  rw [← Functor.LaxBraided.braided,self_spec (split_of_isAlgClosed C k),F.map_smul,F.map_id,
    Linear.comp_smul,Category.comp_id,Linear.smul_comp,Category.id_comp]
  rfl

variable (k C) in
theorem raw_bound :
    Finite (Skeleton C)ˣ ∧
      (Nat.card (Skeleton C)ˣ : ℝ) ≤ fusionGlobalFPDim (C := C) k := by
  let := SimpleClass.fintype k C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let (u : (Skeleton C)ˣ) : Simple (rep u) := (invertible u).simple
  let f (u : (Skeleton C)ˣ) : SimpleClass C := .of (rep u)
  have inj : Function.Injective f := by
    intro x y h
    apply Units.ext
    simpa only [rep,toSkeleton_fromSkeleton_obj] using
      toSkeleton_eq_toSkeleton_iff.mpr (SimpleClass.of_eq_iff.mp h)
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := SimpleClass C)] at le
  exact ⟨Finite.of_injective f inj,le_trans (by exact_mod_cast le) (rank_le_globalFPDim k)⟩

variable {G H : Type u} [CommGroup G] [CommGroup H] [Finite G]

/-- A metric quotient forces at least one distinct invertible class for every label.
If the dimension is exhausted, every simple is invertible and no labels are repeated. -/
theorem recognize (q : PreMetricForm k G) (m : q.IsMetric)
    (p : H →* G) (sur : Function.Surjective p) (w : H →* (Skeleton C)ˣ)
    (value : ∀ x, raw k C (w x) = q.q (p x))
    (dim : fusionGlobalFPDim (C := C) k = Nat.card G) :
    IsPointedTensorCategory (C := C) ∧
      ∃ e : G ≃* (Skeleton C)ˣ, (∀ x, raw k C (e x) = q.q x) ∧ ∀ x, e (p x) = w x := by
  have one : raw k C 1 = 1 := by rw [← w.map_one,value,map_one,q.q_one]
  have le : w.ker ≤ p.ker := by
    intro x hx
    change w x = 1 at hx
    apply m
    intro y
    obtain ⟨z,rfl⟩ := sur y
    rw [polarization,← map_mul,← value,← value,← value,map_mul,hx,one_mul,
      one,one_mul,div_self']
  obtain ⟨r,hr⟩ := sur.hasRightInverse
  have inj : Function.Injective (w ∘ r) := by
    intro x y h
    have t : p (r x / r y) = 1 := le (show w _ = 1 by rw [map_div,div_eq_one]; exact h)
    rwa [map_div,hr x,hr y,div_eq_one] at t
  obtain ⟨fin,b⟩ := raw_bound k C
  have a := Nat.card_le_card_of_injective _ inj
  rw [dim] at b
  have eq : Nat.card G = Nat.card (Skeleton C)ˣ := le_antisymm a (by exact_mod_cast b)
  have bij := (Nat.bijective_iff_injective_and_card _).mpr ⟨inj,eq⟩
  have d (x : H) : w (r (p x)) = w x := by
    obtain ⟨y,hy⟩ := bij.surjective (w x)
    have t : p (r y / x) = 1 := le (show w _ = 1 by rw [map_div,div_eq_one]; exact hy)
    rw [map_div,hr y,div_eq_one] at t
    rw [← t]
    exact hy
  let t : G →* (Skeleton C)ˣ := MonoidHom.mk' (w ∘ r) (by
    intro x y
    obtain ⟨u,rfl⟩ := sur x
    obtain ⟨v,rfl⟩ := sur y
    simp only [Function.comp_apply,← map_mul p,d,map_mul w])
  exact ⟨(pointed_iff_card_units k).mpr (by rw [dim,eq]),
    MulEquiv.ofBijective t bij,fun x => (value (r x)).trans (congrArg q.q (hr x)),d⟩

end CatLib.PointedBraiding
