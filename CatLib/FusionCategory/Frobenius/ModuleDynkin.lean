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
  have sym (i j : J) : m i j = m j i := by
    apply Nat.cast_injective (R:=ℤ)
    exact (moduleActionMatrix_symm ℂ ss sd).apply i j
  obtain ⟨d,⟨hd,_⟩,_⟩ := existsUnique_moduleFPDimension ℂ irr ss
  let w (i : J) := d i.rep
  have fp (i : J) : ∑ j, (m i j : ℝ) * w j = fusionFPDim ℂ X * w i := by
    simpa only [w,m,moduleActionMatrix,Int.cast_natCast] using hd.actionMatrix ℂ ss X i
  have small : fusionFPDim ℂ X < 2 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (div_le_self Real.pi_pos.le (show 1 ≤ (h:ℝ) by exact_mod_cast (show 1 ≤ h by omega)))
      (div_pos Real.pi_pos (by exact_mod_cast (show 0 < h by omega)))
    rw [Real.cos_zero] at this
    rw [dim]
    linarith
  let a := actionDualAdjunction M X X
  have unit (i : J) :
      a.unit.app i.rep ≫ a.counit.app i.rep = -(fusionFPDim ℂ X : ℂ) • 𝟙 i.rep := by
    change ((λₗ[C] i.rep).inv ≫ (actionRight C i.rep).map (η_ X X) ≫ (αₗ X X i.rep).hom) ≫
      ((αₗ X X i.rep).inv ≫ (actionRight C i.rep).map (ε_ X X) ≫ (λₗ[C] i.rep).hom) = _
    rw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
      ← (actionRight C i.rep).map_comp_assoc,loop,Functor.map_smul,(actionRight C i.rep).map_id,
      Linear.smul_comp,Category.id_comp,Linear.comp_smul,Iso.inv_hom_id]
  obtain ⟨z,row⟩ := Semisimple.adjunction_weights ss a m (fun _ _ => rfl)
    (simple m sym w hd.simple_pos fp small) sym _ unit
  have diag := loopless_of_negative m sym w hd.simple_pos fp small z row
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
  exact G.dynkin_of_eigenvalue (by omega) w hd.simple_pos (by rw [← dim]; exact funext fp)

end CatLib
