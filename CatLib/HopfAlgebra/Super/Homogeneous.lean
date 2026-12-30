/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:09:09 +08:00
-/
module

public import CatLib.Algebra.BoolSign
public import CatLib.TensorCategory.Tannaka.Homogeneous

/-! # Homogeneous calculation with a parity involution

These are the even and odd projectors of the tensor-category API,
written on elements of vector spaces of arbitrary dimension. A sign
on the middle two factors of a tensor product can then be inserted
directly in a bilinear map.
-/

@[expose] public section
noncomputable section
namespace CatLib.Super
open CategoryTheory Tannaka
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {A B C : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C]

def HasDegree (p : Module.End k A) (i : Bool) (x : A) : Prop := p x = BoolSign.oriented i x

def power (p : Module.End k A) (i : Bool) : Module.End k A :=
  if i then p else LinearMap.id

theorem sign_map (f : A →ₗ[k] B) (i : Bool) (x : A) : f (BoolSign.oriented i x) = BoolSign.oriented i (f x) := by
  cases i <;> simp [BoolSign.oriented]

theorem sign_sign (i j : Bool) (x : A) : BoolSign.oriented i (BoolSign.oriented j x) = BoolSign.oriented (i ^^ j) x := by
  cases i <;> cases j <;> simp [BoolSign.oriented]

theorem power_add {p : Module.End k A} (h : ∀ x, p (p x) = x) (i j : Bool) (x : A) :
    power p i (power p j x) = power p (i ^^ j) x := by
  cases i <;> cases j <;> simp [power,h]

theorem HasDegree.power_apply {p : Module.End k A} {i : Bool} {x : A}
    (h : HasDegree p i x) (j : Bool) : power p j x = BoolSign.oriented (i && j) x := by
  cases j
  · simp [power,BoolSign.oriented]
  · simpa [power] using (show p x = BoolSign.oriented i x from h)

variable [NeZero (2 : k)]

def proj (p : Module.End k A) (i : Bool) : Module.End k A :=
  if i then (Parity.odd k (ModuleCat.ofHom p)).hom else (Parity.even k (ModuleCat.ofHom p)).hom

omit [NeZero (2 : k)] in
theorem proj_false (p : Module.End k A) (x : A) :
    proj p false x = (2 : k)⁻¹ • (x + p x) := rfl

omit [NeZero (2 : k)] in
theorem proj_true (p : Module.End k A) (x : A) :
    proj p true x = (2 : k)⁻¹ • (x - p x) := rfl

theorem decompose (p : Module.End k A) (x : A) : proj p false x + proj p true x = x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (Parity.even_add_odd k (ModuleCat.ofHom p))) x

omit [NeZero (2 : k)] in
theorem proj_degree {p : Module.End k A} (hp : ∀ x, p (p x) = x) (i : Bool) (x : A) :
    HasDegree p i (proj p i x) := by
  cases i
  · simp only [HasDegree,proj_false,map_smul,map_add,hp,BoolSign.oriented,ite_false,Bool.false_eq_true,
      add_comm (p x) x]
  · simp only [HasDegree,proj_true,map_smul,map_sub,hp,BoolSign.oriented,ite_true,← neg_sub x (p x),
      smul_neg]

theorem HasDegree.project {p : Module.End k A} {i : Bool} {x : A}
    (h : HasDegree p i x) (j : Bool) : proj p j x = if i = j then x else 0 := by
  have two : (2:k)⁻¹ • (x+x) = x := by
    rw [← two_smul k,inv_smul_smul₀ (NeZero.ne (2:k))]
  unfold HasDegree BoolSign.oriented at h
  cases i <;> cases j <;> simp [proj_false,proj_true,h,two,sub_eq_add_neg]

@[elab_as_elim] theorem degree_induction {p : Module.End k A} (hp : ∀ x, p (p x) = x)
    {P : A → Prop} (x : A) (add : ∀ a b, P a → P b → P (a+b))
    (homogeneous : ∀ i a, HasDegree p i a → P a) : P x := by
  rw [← decompose p x]
  exact add _ _ (homogeneous _ _ (proj_degree hp false x))
    (homogeneous _ _ (proj_degree hp true x))

/-- On degree i in the first argument apply the i-th power of q
to the second. For parity q this inserts the Koszul sign. -/
def twist (p : Module.End k A) (q : Module.End k B) (m : A →ₗ[k] B →ₗ[k] C) :
    A →ₗ[k] B →ₗ[k] C :=
  m.comp (proj p false) + m.compl₁₂ (proj p true) q

theorem twist_apply {p : Module.End k A} {i : Bool} {x : A} (h : HasDegree p i x)
    (q : Module.End k B) (m : A →ₗ[k] B →ₗ[k] C) (y : B) :
    twist p q m x y = m x (power q i y) := by
  change m (proj p false x) y + m (proj p true x) (q y) = _
  rw [h.project,h.project]
  cases i <;> simp [power]

end CatLib.Super
