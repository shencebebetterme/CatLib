/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:11:19 +08:00
-/
module

public import CatLib.TwoCategory.Center.Bitorsor

/-! # The two balanced products of a bitorsor with its opposite

For a `(G,H)`-bitorsor, simultaneously translating the two coordinates
by `H` realizes balancing against the inverse translation on the
opposite bitorsor. The left displacement is the universal balanced
map to the regular `G`-biset. The right displacement gives the
corresponding universal map to the regular `H`-biset.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
set_option backward.isDefEq.respectTransparency false
variable {G H P : Type*} [Group G] [Group H]

namespace Bitorsor

/-- Every isomorphism of groups yields a bitorsor on the target.
The right action is ordinary right multiplication. -/
def ofIso (e : G ≃* H) : Bitorsor G H H where
  left := {
    smul := fun g h => e g * h
    one_smul := fun h => show e 1 * h = h by simp
    mul_smul := fun g g' h => show e (g * g') * h = e g * (e g' * h) by
      rw [map_mul, mul_assoc]
    sdiv := fun a b => e.symm (a / b)
    sdiv_smul' := fun a b => show e (e.symm (a / b)) * b = a by simp
    smul_sdiv' := fun g a => show e.symm (e g * a / a) = g by simp }
  right := {
    smul := fun g h => h * g.unop
    one_smul := fun h => mul_one h
    mul_smul := fun g g' h => (mul_assoc h g'.unop g.unop).symm
    sdiv := fun a b => .op (b⁻¹ * a)
    sdiv_smul' := fun a b => mul_inv_cancel_left b a
    smul_sdiv' := fun g a => congrArg MulOpposite.op (inv_mul_cancel_left a g.unop) }
  exchange p g h := (mul_assoc (e g) p h).symm

theorem ofIso_iso (e : G ≃* H) : (ofIso e).iso 1 = e := by
  ext g
  apply ((ofIso e).R 1).injective
  rw [iso_spec]
  change e g * 1 = 1 * e g
  rw [mul_one, one_mul]

section Balanced
variable {A D J : Type*}

/-- Simultaneous invariance is balancing against the opposite torsor,
whose action is inverse translation. -/
def Balanced (b : P → J ≃ P) (D : Type*) :=
  {f : P → P → D // ∀ x y h, f (b x h) (b y h) = f x y}

/-- A pair of commuting simply transitive orbits identifies the
quotient by simultaneous translation with the other acting set.
The statement is universal in the target of the balanced maps. -/
def orbitQuotient (a : P → A ≃ P) (b : P → J ≃ P)
    (exchange : ∀ p g h, a (b p h) g = b (a p g) h) (p : P) (D : Type*) :
    (A → D) ≃ Balanced b D where
  toFun φ := ⟨fun x y => φ ((a y).symm x), fun x y h => by
    apply congrArg φ
    apply (a (b y h)).injective
    rw [Equiv.apply_symm_apply, exchange, Equiv.apply_symm_apply]⟩
  invFun f g := f.val (a p g) p
  left_inv φ := funext fun g => congrArg φ ((a p).symm_apply_apply g)
  right_inv f := by
    apply Subtype.ext
    funext x y
    obtain ⟨h, rfl⟩ := (b p).surjective y
    change f.val (a p ((a (b p h)).symm x)) p = f.val x (b p h)
    rw [← f.property _ p h, ← exchange, Equiv.apply_symm_apply]

/-- Swapping the two entries preserves simultaneous invariance. -/
def flipBalanced (b : P → J ≃ P) (D : Type*) : Balanced b D ≃ Balanced b D where
  toFun f := ⟨fun x y => f.val y x, fun x y h => f.property y x h⟩
  invFun f := ⟨fun x y => f.val y x, fun x y h => f.property y x h⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Balanced

variable (B : Bitorsor G H P) (p : P)

theorem L_one : B.L p 1 = p :=
  letI := B.left
  one_smul G p

theorem R_one : B.R p 1 = p :=
  letI := B.right
  one_smul Hᵐᵒᵖ p

/-- The inverse bitorsor reverses the sides and acts by inverses. -/
def opposite : Bitorsor H G P where
  left := {
    nonempty := B.left.nonempty
    smul := fun h p => B.R p h⁻¹
    one_smul := fun p => show B.R p (1 : H)⁻¹ = p by rw [inv_one, B.R_one]
    mul_smul := fun h k p => show B.R p (h * k)⁻¹ = B.R (B.R p k⁻¹) h⁻¹ by
      rw [mul_inv_rev, B.R_mul]
    sdiv := fun p q => ((B.R q).symm p)⁻¹
    sdiv_smul' := fun x y => show B.R y (((B.R y).symm x)⁻¹)⁻¹ = x by simp
    smul_sdiv' := fun h y => show ((B.R y).symm (B.R y h⁻¹))⁻¹ = h by simp }
  right := {
    nonempty := B.left.nonempty
    smul := fun g p => B.L p g.unop⁻¹
    one_smul := fun p => show B.L p (1 : G)⁻¹ = p by rw [inv_one, B.L_one]
    mul_smul := fun g k p =>
      show B.L p (k.unop * g.unop)⁻¹ = B.L (B.L p k.unop⁻¹) g.unop⁻¹ by
        rw [mul_inv_rev, B.L_mul]
    sdiv := fun p q => .op (((B.L q).symm p)⁻¹)
    sdiv_smul' := fun x y => show B.L y (((B.L y).symm x)⁻¹)⁻¹ = x by simp
    smul_sdiv' := fun g y =>
      show MulOpposite.op (((B.L y).symm (B.L y g.unop⁻¹))⁻¹) = g by simp }
  exchange p h g := (B.switch p g⁻¹ h⁻¹).symm

theorem opposite_iso : B.opposite.iso p = (B.iso p).symm := by
  ext h
  apply (B.opposite.R p).injective
  rw [B.opposite.iso_spec]
  change B.R p h⁻¹ = B.L p (((B.iso p).symm h)⁻¹)
  rw [← map_inv, B.iso_symm_spec]

/-- The inverse bitorsor acts by the strict inverse on centers. -/
theorem centers_opposite (K : Type*) [AddCommGroup K] :
    (B.centers p K).functor.comp (B.opposite.centers p K).functor =
      CategoryTheory.Pseudofunctor.id _ := by
  change (transport (B.iso p) K).comp (transport (B.opposite.iso p) K) = _
  rw [B.opposite_iso, transport_inverse]

/-- Diagonal invariance expresses the ordinary balancing relation
against the left action of the opposite bitorsor. -/
theorem balanced_iff {D : Type*} (f : P → P → D) :
    (∀ x y h, f (B.R x h) (B.R y h) = f x y) ↔
      ∀ x y h, f (B.R x h) y = f x (B.opposite.L y h) := by
  change _ ↔ ∀ x y h, f (B.R x h) y = f x (B.R y h⁻¹)
  constructor
  · intro d x y h
    have t := d x (B.R y h⁻¹) h
    rwa [← B.R_mul, inv_mul_cancel, B.R_one] at t
  · intro d x y h
    rw [d, ← B.R_mul, mul_inv_cancel, B.R_one]

/-- The balancing relation on the product in the opposite order. -/
theorem balanced_iff_rev {D : Type*} (f : P → P → D) :
    (∀ x y g, f (B.L x g) (B.L y g) = f x y) ↔
      ∀ x y g, f (B.opposite.R x g) y = f x (B.L y g) := by
  change _ ↔ ∀ x y g, f (B.L x g⁻¹) y = f x (B.L y g)
  constructor
  · intro d x y g
    have t := d (B.L x g⁻¹) y g
    rw [← B.L_mul, mul_inv_cancel, B.L_one] at t
    exact t.symm
  · intro d x y g
    rw [← d, ← B.L_mul, inv_mul_cancel, B.L_one]

/-- The balanced product of the bitorsor and its opposite is the
regular `G`-biset. The projection is the left displacement. -/
def leftBalanced (D : Type*) : (G → D) ≃ Balanced B.R D :=
  orbitQuotient B.L B.R B.switch p D

/-- The opposite order gives the regular `H`-biset. -/
def rightBalanced (D : Type*) : (H → D) ≃ Balanced B.L D :=
  (orbitQuotient B.R B.L (fun x h g => (B.switch x g h).symm) p D).trans (flipBalanced _ _)

theorem leftBalanced_apply {D : Type*} (f : G → D) (x y : P) :
    (B.leftBalanced p D f).val x y = f ((B.L y).symm x) := rfl

theorem rightBalanced_apply {D : Type*} (f : H → D) (x y : P) :
    (B.rightBalanced p D f).val x y = f ((B.R x).symm y) := rfl

/-- The first balanced projection intertwines both outer actions. -/
theorem left_equivariant (x y : P) (g k : G) :
    (B.L (B.L y k)).symm (B.L x g) = g * (B.L y).symm x * k⁻¹ := by
  apply (B.L (B.L y k)).injective
  rw [Equiv.apply_symm_apply, ← B.L_mul, inv_mul_cancel_right, B.L_mul, Equiv.apply_symm_apply]

/-- The second balanced projection intertwines both outer actions. -/
theorem right_equivariant (x y : P) (h k : H) :
    (B.R (B.R x h)).symm (B.R y k) = h⁻¹ * (B.R x).symm y * k := by
  apply (B.R (B.R x h)).injective
  rw [Equiv.apply_symm_apply, ← B.R_mul, ← mul_assoc, mul_inv_cancel_left,
    B.R_mul, Equiv.apply_symm_apply]

end Bitorsor

end CatLib.TwoCategory.HigherCenter
