/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:09:59 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Global

/-! # The double of a labelled 4-simplex

Glue two copies along all five tetrahedra with opposite orientations.
The incidences below account for the opposite traversal of the negative
pentagon. The complete-state formula pairs all five slots, with the
last two dual vectors placed on the positive simplex.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ.Simplex
open CategoryTheory Bicategory Gray
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    (s : Simplex G)

/-- The tetrahedron order is `0123 0134 1234 0124 0234`. -/
def faces : Slot → Tetra G := slots s.q0123 s.q0134 s.q1234 s.q0124 s.q0234

/-- One copy of each orientation. The second traversal reverses the first. -/
def matching : (Σ _ : Bool, Slot) ≃ Slot ⊕ Slot where
  toFun j := match j.1 with
    | true => slots (.inl .one) (.inl .two) (.inl .three) (.inr .four) (.inr .five) j.2
    | false => slots (.inl .five) (.inl .four) (.inr .three) (.inr .two) (.inr .one) j.2
  invFun
    | .inl i => slots ⟨true,.one⟩ ⟨true,.two⟩ ⟨true,.three⟩ ⟨false,.two⟩ ⟨false,.one⟩ i
    | .inr i => slots ⟨false,.five⟩ ⟨false,.four⟩ ⟨false,.three⟩ ⟨true,.four⟩ ⟨true,.five⟩ i
  left_inv := by rintro ⟨b,i⟩; cases b <;> cases i <;> rfl
  right_inv := by rintro (i | i) <;> cases i <;> rfl

/-- The closed two-simplex network obtained by pairing matching faces. -/
def double : Network G Slot Bool where
  tetra := s.faces
  simplex := fun _ => s
  pos := id
  incidence := matching
  matchesFace := by rintro ⟨b,i⟩; cases b <;> cases i <;> rfl

variable {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B] (h : TensorLinear k G)
    (T : ∀ X Y : B, CyclicTrace k (X ⟶ Y) k)

/-- On decomposable inputs the network is the product of the two traces.
The orientation signs determine on which side each dual vector occurs. -/
theorem double_apply (x : ∀ i, (s.faces i).Pos) (y : ∀ i, (s.faces i).Neg) :
    s.double.action h T (PiTensorProduct.tprod k x ⊗ₜ[k] PiTensorProduct.tprod k y) =
      (T _ _).tr s.start (s.positive (x .one) (x .two) (x .three) (y .four) (y .five)) *
      (T _ _).tr s.start (s.negative (x .five) (x .four) (y .three) (y .two) (y .one)) := by
  rw [Network.action_apply, Fintype.prod_bool]
  rfl

end CatLib.TwoCategory.StateSum.TenJ.Simplex
