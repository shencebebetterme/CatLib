/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:53:35 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedFrame
public import CatLib.FusionCategory.Grading.Strong
public import CatLib.TensorCategory.Extension.Homogeneous

/-! # Translating fusion gradings to the abelian crossed product presentation -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory Limits MonoidalCategory Topologizing
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

def block (g : G) : Topologizing C where
  obj := γ.component k C g
  zero := (γ.component k C g).prop_zero
  sub f _ := (γ.component k C g).prop_of_mono f
  quot f _ := (γ.component k C g).prop_of_epi f
  sum {A B} p q := (γ.component k C g).prop_of_iso (biprod.isoProd A B).symm
    ((γ.component k C g).prop_prod A B p q)

theorem blocks : Decomposition γ.block where
  separated := fun _ _ e X a b => (IsZero.iff_id_eq_zero _).mpr (γ.hom_eq_zero_of_ne a b e _)
  total X := by
    obtain ⟨n,V,⟨e⟩⟩ := exists_rep_decomposition k X
    have t : Span γ.block (⨁ fun i => (V i).rep) := by
      unfold Span
      rw [← biproduct.total]
      apply Supported.sum
      intro i _
      exact Supported.single (γ.degree (V i))
        ⟨(V i).rep,(γ.component_simple_rep _ _).mpr rfl,_,_,rfl⟩
    simpa only [Span,Iso.hom_inv_id] using t.through e.hom e.inv

def linearGrading : LinearGrading k C G where
  grading := {
    π := γ.blocks.π
    idem := γ.blocks.idem
    orthogonal := γ.blocks.orthogonal
    total := γ.blocks.sum
    one := (γ.blocks.grade _ _).mpr (γ.component k C 1).prop_unit
    tensor := fun p q => (γ.blocks.grade _ _).mpr (γ.tensor_support
      ((γ.blocks.grade _ _).mp p) ((γ.blocks.grade _ _).mp q)) }

theorem linearGrading_iff (g : G) (X : C) :
    γ.linearGrading.component g X ↔ γ.component k C g X := γ.blocks.grade g X

theorem crossed_iff_linear : γ.IsStrong ↔ γ.linearGrading.IsStrong := by
  rw [γ.strong_iff]
  exact forall_congr' fun g => exists_congr fun X => and_congr_left' (γ.linearGrading_iff g X).symm

abbrev Frame := γ.linearGrading.Frame

def IsStrong.frame {γ : FusionGrading k C G} (h : γ.IsStrong) : γ.Frame :=
  (γ.crossed_iff_linear.mp h).frame

end CatLib.FusionGrading
