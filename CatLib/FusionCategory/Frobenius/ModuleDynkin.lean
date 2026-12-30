/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:44:50 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.AdjunctionWeights
public import CatLib.FusionCategory.FibonacciAction
public import CatLib.FusionCategory.Frobenius.NegativeLoop
public import CatLib.FusionCategory.Frobenius.DynkinCoxeter
public import CatLib.FusionCategory.GeneratorAction

/-! # ADE fusion graphs for module categories

The self-duality of the acting object has negative loop scalar. This
excludes tadpoles even for module categories without a chosen module trace.
All dimensions in the graph are dimensions of actual Hom spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Frobenius.SmallGraph
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (M : Type u) [Category* M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M ℂ]

local notation "J" => SimpleClass M

/-- The adjacency entries are the multiplicities of the simple module
objects under the action of X. -/
def IsADEModuleGraph (X : C) (h : ℕ) : Prop :=
  ∃ (G : RootedGraph.{u}) (e : J ≃ G.V), (∃ p, G.IsADEAt p h) ∧
    ∀ i j, G.adj (e i) (e j) = Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep)

variable [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C:=C) (M:=M))

omit [FiniteAbelianCategory ℂ M] [Nonempty J] in
theorem actionDualAdjunction_loop {X : C} [ExactPairing X X] {t : ℂ}
    (loop : η_ X X ≫ ε_ X X = t • 𝟙 (𝟙_ C)) (x : M) :
    (actionDualAdjunction M X X).unit.app x ≫ (actionDualAdjunction M X X).counit.app x =
      t • 𝟙 x := by
    change ((λₗ[C] x).inv ≫ (actionRight C x).map (η_ X X) ≫ (αₗ X X x).hom) ≫
      ((αₗ X X x).inv ≫ (actionRight C x).map (ε_ X X) ≫ (λₗ[C] x).hom) = _
    rw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
      ← (actionRight C x).map_comp_assoc,loop,Functor.map_smul,(actionRight C x).map_id,
      Linear.smul_comp,Category.id_comp,Linear.comp_smul,Iso.inv_hom_id]

theorem fpDim_lt_two_of_coxeter {X : C} {h : ℕ} (hn : 3 ≤ h)
    (dim : fusionFPDim ℂ X = 2 * Real.cos (Real.pi / h)) : fusionFPDim ℂ X < 2 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (div_le_self Real.pi_pos.le (show 1 ≤ (h:ℝ) by exact_mod_cast (show 1 ≤ h by omega)))
      (div_pos Real.pi_pos (by exact_mod_cast (show 0 < h by omega)))
    rw [Real.cos_zero] at this
    rw [dim]
    linarith

omit [Nonempty J] in
include ss in
/-- Any self-dual action matrix admits the common strictly positive
eigenvector of the action. Connectedness is not required. -/
theorem selfdual_action_graph [Fintype J] (X : C) [q : ExactPairing X X]
    (m : J → J → ℕ) (entry : ∀ i j, m i j = Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep)) :
    (∀ i j, m i j = m j i) ∧ ∃ w : J → ℝ, (∀ i, 0 < w i) ∧
      ∀ i, ∑ j, (m i j : ℝ) * w j = fusionFPDim ℂ X * w i := by
  let := SimpleClass.fintype ℂ C
  let sd : Xᘁ ≅ X := rightDualIso (RightRigidCategory.rightDual X).exact q
  have sym (i j : J) : m i j = m j i := by
    rw [entry,entry]
    apply Nat.cast_injective (R:=ℤ)
    exact (moduleActionMatrix_symm ℂ ss sd).apply i j
  obtain ⟨d,hd⟩ := exists_moduleFPDimension (C := C) (M := M) ℂ
  let w (i : J) := d i.rep
  have fp (i : J) : ∑ j, (m i j : ℝ) * w j = fusionFPDim ℂ X * w i := by
    simpa only [w,entry,moduleActionMatrix,Int.cast_natCast] using hd.actionMatrix ℂ ss X i
  exact ⟨sym,w,hd.simple_pos,fp⟩

include ss irr in
/-- The graph of any simple tensor generator of dimension 2 cos(π/h)
with negative self-duality loop is a connected ADE diagram of Coxeter
number h. -/
theorem IsTensorGenerator.ade_moduleGraph {X : C} [Simple X] [q : ExactPairing X X]
    (gen : IsTensorGenerator X) {h : ℕ} (hn : 3 ≤ h)
    (dim : fusionFPDim ℂ X = 2 * Real.cos (Real.pi / h))
    (loop : η_ X X ≫ ε_ X X = -(fusionFPDim ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    IsADEModuleGraph M X h := by
  let := FiniteAbelianCategory.finite_simples (C:=C) (k:=ℂ)
  let := FiniteAbelianCategory.finite_simples (C:=M) (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass M)
  let sd : Xᘁ ≅ X := rightDualIso (RightRigidCategory.rightDual X).exact q
  let m (i j : J) := Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep)
  obtain ⟨sym,w,pos,fp⟩ := selfdual_action_graph M ss X m (fun _ _ => rfl)
  have small := fpDim_lt_two_of_coxeter hn dim
  let a := actionDualAdjunction M X X
  have unit (i : J) := actionDualAdjunction_loop M loop i.rep
  obtain ⟨z,row⟩ := Semisimple.adjunction_weights ss a m (fun _ _ => rfl)
    (simple m sym w pos fp small) sym _ unit
  have diag := loopless_of_negative m sym w pos fp small z row
  let x : J := Classical.arbitrary _
  let G : RootedGraph.{u} := {
    V := J
    tip := x
    adj := fun i j => m i j
    nat := fun i j => ⟨m i j,rfl⟩
    symm := Matrix.IsSymm.ext (fun i j => congrArg Nat.cast (sym j i))
    diag := fun i => by simp [diag]
    connected := fun P p step => gen.action_connected ℂ ss sd irr x P p fun i j hi ne =>
      step i j hi (Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun e => ne
        (congrArg (Nat.cast : ℕ → ℤ) e |>.trans Nat.cast_zero))) }
  refine ⟨G,Equiv.refl _,?_,fun _ _ => rfl⟩
  exact G.dynkin_of_eigenvalue (by omega) w pos (by rw [← dim]; exact funext fp)

end CatLib
