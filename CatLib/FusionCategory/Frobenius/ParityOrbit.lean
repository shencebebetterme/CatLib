/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:47:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityFusion
public import CatLib.FusionCategory.Frobenius.LocalBlockRestrictedSymmetry

/-! # The four supports of a restricted exchange corner -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Exchange
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {D : Cut ℂ A}
local notation "L" => LinearTensorProduct ℂ A A
local notation "P" => Pair D

open BlockMorita LocalBlock LocalTrace
variable {U V J : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    {E : ObjectProperty A} [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E]

/-- A tensor-closed support in the first diagonal containing the internal end. -/
structure OrbitData (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
    (J : A) (E : ObjectProperty A) : Prop where
  hj : block u v J
  he : E ≤ block u u
  one : E U
  mem : E (J ⊗ (Jᘁ : A))
  dual {X} : E X → E (Xᘁ : A)

namespace OrbitData
variable (d : OrbitData u v J E)
local notation "M" => orbit E J
local notation "N" => rightOrbit (Jᘁ : A) E
local notation "F" => rightOrbit (Jᘁ : A) (orbit E J)

theorem attach {X Y Z : A} {S T R : ObjectProperty A}
    (m : ∀ a b, S a → T b → R (a ⊗ b))
    (x : rightOrbit Z S X) (y : T Y) : rightOrbit Z R (X ⊗ Y) := by
  obtain ⟨W,hW,⟨r⟩⟩ := x
  exact ⟨W ⊗ Y,m W Y hW y, ⟨(r.map (tensorRight Y)).trans (Retract.ofIso (α_ Z W Y))⟩⟩

theorem contract {X Y : A} {T : ObjectProperty A} [T.IsStableUnderRetracts]
    [ObjectProperty.TensorLE E T T] (h : E (J ⊗ (Jᘁ : A))) (x : M X)
    (y : rightOrbit (Jᘁ : A) T Y) : T (X ⊗ Y) := by
  obtain ⟨W,hW,⟨r⟩⟩ := y
  exact T.prop_of_retract ((r.map (tensorLeft X)).trans (Retract.ofIso (α_ X (Jᘁ : A) W).symm))
    (ObjectProperty.prop_tensor (back h X x) hW)

include d

omit [Simple U] [Simple V] [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E] in
theorem first : M J := orbit_mem d.one d.hj

omit [Simple V] [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E] in
theorem second : N (Jᘁ : A) :=
  ⟨U,d.one,⟨Retract.ofIso (columnIso u ⟨Jᘁ,dual_column u d.hj.1⟩).symm⟩⟩

omit [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E] in
theorem unit [Simple J] : F V := by
  let X : Block u v := ⟨J,d.hj⟩
  let : Simple X.obj := inferInstanceAs (Simple J)
  let := LocalBlock.simple u v X
  exact ⟨J,d.first,⟨unitSummand X⟩⟩

omit [Simple U] [Simple V] [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E] in
theorem supM : M ≤ block u v := orbit_supported d.he d.hj
omit [Simple U] [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E] in
theorem supN : N ≤ block v u := rightOrbit_supported u v d.hj d.he
omit [Simple U] [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E] in
theorem supF : F ≤ block v v := by
  rintro X ⟨W,hW,⟨r⟩⟩
  exact block_of_retract v v r (tensor_mem_block v v (dual_row v d.hj.2) (d.supM _ hW).2)

omit [Simple U] [Simple V] [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E] in
theorem dualM {X : A} (h : M X) : N (Xᘁ : A) := by
  obtain ⟨W,hW,⟨r⟩⟩ := h
  let b : Retract (Xᘁ : A) ((W ⊗ J)ᘁ : A) :=
    ⟨r.rᘁ,r.iᘁ,by rw [← comp_rightAdjointMate,r.retract,rightAdjointMate_id]⟩
  exact ⟨Wᘁ,d.dual hW,⟨b.trans (Retract.ofIso (rightDualTensorIso W J))⟩⟩

omit d in
theorem dualR {X : A} {T R : ObjectProperty A} (h : rightOrbit (Jᘁ : A) T X)
    (s : ∀ W, T W → R (Wᘁ : A)) : orbit R J (Xᘁ : A) := by
  obtain ⟨W,hW,⟨r⟩⟩ := h
  let b : Retract (Xᘁ : A) (((Jᘁ : A) ⊗ W)ᘁ : A) :=
    ⟨r.rᘁ,r.iᘁ,by rw [← comp_rightAdjointMate,r.retract,rightAdjointMate_id]⟩
  let i := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) J).some
  exact ⟨Wᘁ,s W hW,⟨b.trans (Retract.ofIso
    (rightDualTensorIso (Jᘁ : A) W ≪≫ whiskerLeftIso (Wᘁ : A) i.symm))⟩⟩

omit [Simple U] [Simple V] [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E] in
theorem dualN {X : A} (h : N X) : M (Xᘁ : A) :=
  dualR h (fun _ e => d.dual e)

omit [Simple U] [Simple V] [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E] in
theorem dualF {X : A} (h : F X) : F (Xᘁ : A) := by
  obtain ⟨W,hW,⟨r⟩⟩ := dualR (R := N) h (fun _ e => d.dualM e)
  obtain ⟨Y,hY,⟨t⟩⟩ := hW
  exact ⟨Y ⊗ J,forward E J Y hY,⟨(r.trans (t.map (tensorRight J))).trans
    (Retract.ofIso (α_ (Jᘁ : A) Y J))⟩⟩

omit d [E.IsStableUnderRetracts] in
theorem mulE (X Y : A) (a : E X) (b : E Y) : E (X ⊗ Y) :=
  ObjectProperty.prop_tensor a b

omit d [E.IsStableUnderRetracts] in
theorem mulM (X Y : A) (a : E X) (b : M Y) : M (X ⊗ Y) :=
  ObjectProperty.prop_tensor a b

omit [Simple U] [Simple V] in
theorem block_mul {g h : Bool} {x y : L}
    (a : if g then M x.left ∧ N x.right else E x.left ∧ F x.right)
    (b : if h then M y.left ∧ N y.right else E y.left ∧ F y.right) :
    let z := x ⊗ (act g).obj y
    if g ^^ h then M z.left ∧ N z.right else E z.left ∧ F z.right := by
  cases g <;> cases h <;> simp only [Bool.false_eq_true,↓reduceIte] at a b
  · exact ⟨mulE _ _ a.1 b.1,attach (fun _ _ t r => contract d.mem t r) a.2 b.2⟩
  · exact ⟨mulM _ _ a.1 b.1,attach (fun _ _ t r => contract d.mem t r) a.2 b.2⟩
  · exact ⟨contract d.mem a.1 b.2,attach mulE a.2 b.1⟩
  · exact ⟨contract d.mem a.1 b.2,attach mulM a.2 b.1⟩

variable [Simple J]

def unitPair (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A)) :
    Retract (⟨U,V⟩ : L) (𝟙_ L) where
  i := u.i ⊗ₜ[ℂ] v.i
  r := u.r ⊗ₜ[ℂ] v.r
  retract := by
    change (u.i ≫ u.r) ⊗ₜ[ℂ] (v.i ≫ v.r) = 𝟙 U ⊗ₜ[ℂ] 𝟙 V
    rw [u.retract,v.retract]

omit d [Simple U] [Simple V] in
theorem row {x : L} (a : IsIso (u.i ▷ x.left)) (b : IsIso (v.i ▷ x.right)) :
    IsIso ((unitPair u v).i ▷ x) := by
  let e : (⟨U,V⟩ : L) ⊗ x ≅ (𝟙_ L) ⊗ x :=
    LinearTensorProduct.pureIso (asIso (u.i ▷ x.left)) (asIso (v.i ▷ x.right))
  have eq : (unitPair u v).i ▷ x = e.hom := by
    rw [← tensorHom_id]
    change (u.i ⊗ₘ 𝟙 x.left) ⊗ₜ[ℂ] (v.i ⊗ₘ 𝟙 x.right) =
      (u.i ▷ x.left) ⊗ₜ[ℂ] (v.i ▷ x.right)
    rw [tensorHom_id,tensorHom_id]
  rw [eq]
  infer_instance

omit d [Simple U] [Simple V] in
theorem col {x : L} (a : column u x.left) (b : column v x.right) :
    IsIso (x ◁ (unitPair u v).i) := by
  let : IsIso (x.left ◁ u.i) := a
  let : IsIso (x.right ◁ v.i) := b
  let e : x ⊗ (⟨U,V⟩ : L) ≅ x ⊗ (𝟙_ L) :=
    LinearTensorProduct.pureIso (asIso (x.left ◁ u.i)) (asIso (x.right ◁ v.i))
  have eq : x ◁ (unitPair u v).i = e.hom := by
    rw [← id_tensorHom]
    change (𝟙 x.left ⊗ₘ u.i) ⊗ₜ[ℂ] (𝟙 x.right ⊗ₘ v.i) =
      (x.left ◁ u.i) ⊗ₜ[ℂ] (x.right ◁ v.i)
    rw [id_tensorHom,id_tensorHom]
  rw [eq]
  infer_instance

/-- Even coefficients belong to E and J*EJ. Odd coefficients belong to EJ and J*E. -/
def cut (d : OrbitData u v J E) : Cut ℂ A where
  unit := ⟨U,V⟩
  u := unitPair u v
  allowed g x := if g then M x.left ∧ N x.right else E x.left ∧ F x.right
  one := ⟨d.one,d.unit⟩
  mul := d.block_mul
  left {g x} h := by
    cases g
    · exact row (d.he _ h.1).1 (d.supF _ h.2).1
    · exact row (d.supM _ h.1).1 (d.supN _ h.2).1
  right {g x} h := by
    cases g
    · exact col (x := x) (d.he _ h.1).2 (d.supF _ h.2).2
    · exact col (x := x) (d.supM _ h.1).2 (d.supN _ h.2).2

theorem admissible : Admissible d.cut where
  first := inferInstanceAs (Simple U)
  second := inferInstanceAs (Simple V)
  summands {g x y a b} h r t := by
    cases g
    · exact ⟨E.prop_of_retract r h.1,(F).prop_of_retract t h.2⟩
    · exact ⟨(M).prop_of_retract r h.1,(N).prop_of_retract t h.2⟩
  dual g x h := by
    cases g
    · exact ⟨d.dual h.1,d.dualF h.2⟩
    · exact ⟨d.dualN h.2,d.dualM h.1⟩

end OrbitData
end CatLib.Frobenius.Exchange
