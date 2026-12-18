/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:53:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Grading
public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Equivariantization

/-! # The center theorem for locally bounded graded tensor categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false

namespace TensorGrading
variable {G C : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
    (γ : TensorGrading G C) {g h : G} {A B X Y : C}
variable (k : Type*) [Field k] [Linear k C]

/-- Each homogeneous subcategory is finite abelian. -/
class LocallyBounded (γ : TensorGrading G C) (k : Type*) [Field k] [Linear k C] : Prop where
  finite (g : G) : FiniteAbelianCategory k (γ.grade g).FullSubcategory

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [γ.LocallyBounded k]

def centralizer : GradedCentralizer G C where
  P g := γ.grade g⁻¹
  one := by rw [inv_one]; exact γ.one
  prod {g h t A B} p a b := by
    rw [← p,mul_inv_rev]
    exact γ.tensor (g := h⁻¹) (h := g⁻¹) a b
  coend g :=
    let _ := LocallyBounded.finite (γ := γ) (k := k) g⁻¹
    HopfDouble.finiteRelative k (γ.grade g⁻¹).ι

instance dualClosed : (γ.centralizer k).DualClosed where
  left := fun a => γ.left_dual a
  right := fun a => γ.right_dual a

instance decomposes : (γ.centralizer k).Decomposes where
  orthogonal a b p := γ.disjoint a b (fun e => p (inv_injective e))
  pieces X := by
    obtain ⟨n,A,t,a,r,s,e⟩ := γ.pieces X
    exact ⟨n,A,fun i => (t i)⁻¹,fun i => by
      change γ.grade (t i)⁻¹⁻¹ (A i)
      rw [inv_inv]
      exact a i,r,s,e⟩

theorem neutral_support : (γ.centralizer k).P 1 = γ.grade 1 := by
  change γ.grade (1 : G)⁻¹ = _
  rw [inv_one]

theorem hopf_polyad : (γ.centralizer k).polyad.Exact ∧
    (γ.centralizer k).polyad.LeftHopf ∧ (γ.centralizer k).polyad.RightHopf :=
  ⟨inferInstance,(γ.centralizer k).leftHopf,(γ.centralizer k).rightHopf⟩

/-- Every degree contains a nonzero object. -/
def Faithful : Prop := ∀ g, ∃ A, γ.grade g A ∧ 𝟙 A ≠ 0

theorem faithful_system (h : γ.Faithful) : (γ.centralizer k).Faithful := fun g => h g⁻¹

variable [Simple (𝟙_ C)]

/-- Theorem 8.1. The centralizer gives the relative center a
monoidally equivalent model N. In that model the group acts by
strong monoidal functors and the equivariantization is the center. -/
theorem graded_center (h : γ.Faithful) :
    let S := γ.centralizer k
    let N := S.neutral
    (∃ e : S.relative ≌ N, Nonempty e.functor.Monoidal) ∧
      ∃ (_ : CategoricalGroupAction G N) (_ : MonoidalGroupAction G N)
        (e : Center C ≌ EquivariantObject G N), Nonempty e.functor.Monoidal := by
  let S := γ.centralizer k
  have t := γ.faithful_system k h
  refine ⟨⟨S.relativeEquivalence,⟨S.fromRelativeMonoidal⟩⟩,?_⟩
  let := S.groupAction t
  let := S.tensorAction t
  exact ⟨S.groupAction t,S.tensorAction t,S.equivariantization t,⟨S.equivariantizationMonoidal t⟩⟩

end TensorGrading
end CatLib
