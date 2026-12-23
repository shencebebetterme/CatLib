/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:52:30 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.Dimension
public import CatLib.FusionCategory.Core.Maximal

/-! # Simple dimensions divide dimensions upstairs under equivariantization -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
open CategoricalGroupAction EquivariantObject
set_option maxHeartbeats 900000
variable {G k C : Type*} [Group G] [Fintype G] [Field k] [IsAlgClosed k]
  [Category* C] [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
  [Fintype (SimpleClass C)]

omit [IsAlgClosed k] [TensorGroupAction k G C] [Fintype (SimpleClass C)] in
theorem orbit_constituent {A Y : C} [Simple A] (m : Y ⟶ ⨁ orbit G A) [Mono m]
    (i : SimpleClass C) (f : i.rep ⟶ Y) (hf : f ≠ 0) :
    ∃ g : G, Nonempty (i.rep ≅ (act C g).obj A) := by
  have nz : ∃ g, (f ≫ m) ≫ biproduct.π (orbit G A) g ≠ 0 := by
    by_contra! eq
    apply hf
    apply (cancel_mono m).mp
    rw [zero_comp]
    apply biproduct.hom_ext
    intro g
    rw [eq,zero_comp]
  obtain ⟨g,hg⟩ := nz
  let : Simple (orbit G A g) := simple_obj (act C g) A
  let := isIso_of_hom_simple hg
  exact ⟨g,⟨asIso ((f ≫ m) ≫ biproduct.π (orbit G A) g)⟩⟩

theorem orbit_sum {A Y : C} [Simple A] (m : Y ⟶ ⨁ orbit G A) [Mono m] :
    fusionFPDim k Y = ↑(∑ i : SimpleClass C, Module.finrank k (i.rep ⟶ Y)) *
      fusionFPDim k A := by
  rw [fusionFPDim_sum_simples,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases z : Module.finrank k (i.rep ⟶ Y) = 0
  · rw [z,Nat.cast_zero,zero_mul,zero_mul]
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero z)
  obtain ⟨g,⟨e⟩⟩ := orbit_constituent m i f hf
  rw [fusionFPDim_iso k e,
    show fusionFPDim k ((act C g).obj A) = fusionFPDim k A from
      fusionFPDim_map k (act C g) (fun X Y => (Functor.Monoidal.μIso _ X Y).symm)
        (Functor.Monoidal.εIso _).symm A]

theorem orbit_multiple {A Y : C} [Simple A] (m : Y ⟶ ⨁ orbit G A) [Mono m] :
    ∃ n : ℕ, fusionFPDim k Y = n * fusionFPDim k A := by
  refine ⟨∑ i : SimpleClass C, Module.finrank k (i.rep ⟶ Y),?_⟩
  exact orbit_sum m

variable [CharZero k]

theorem simple_multiple (G : Type*) [Group G] [Fintype G] [CategoricalGroupAction G C]
    [TensorGroupAction k G C] (A : C) [Simple A] :
    ∃ Y : EquivariantObject G C, Simple Y ∧
      ∃ n : ℕ, fusionFPDim k Y = n * fusionFPDim k A := by
  let V := (induction G C).obj A
  let U := forget G C
  have nz : ¬ IsZero V := by
    intro z
    have eq : inductionπ G A = 0 := (U.map_isZero z).eq_of_src _ _
    exact id_nonzero A (by rw [← inductionι_π G A,eq,comp_zero])
  obtain ⟨Y,s,f,m⟩ := (LocallyFinite.finite_length (k := k) V).exists_simple_mono nz
  let := isTensorFunctor_of_fusion k U
  obtain ⟨n,d⟩ := orbit_multiple (k := k) (G := G) (A := A) (U.map f)
  exact ⟨Y,s,n,(fusionFPDim_map k U (fun _ _ => Iso.refl _) (Iso.refl _) Y).symm.trans d⟩

end CatLib.PrimeDegrees
