/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:09:00 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension
public import CatLib.GroupTheory.QuadraticBicharacter

/-! # The character marking of a Lagrangian extension -/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle Multiplicative
open scoped Classical
attribute [local instance] rootableByUnitsOfIsAlgClosed
universe u
variable {B k : Type u} [CommGroup B] [Field k] [Finite B] {β γ : B → B → B → kˣ}
namespace LagrangianExtension
variable (X Y : LagrangianExtension k B)

/-- Polarization evaluated on a lift of a quotient element. -/
def pairing (l : X.p.ker) (b : B) : kˣ :=
  polarization X.form.q l (X.surjective b).choose

theorem pairing_apply (l : X.p.ker) (x : X.E) :
    X.pairing l (X.p x) = polarization X.form.q l x := by
  let q : quadraticForms X.E kˣ := ⟨X.form.q,X.form.inv,X.form.polar_mul⟩
  apply QuotientTwist.fixed (p := X.p) (f := bilinear q l) _ (X.surjective (X.p x)).choose_spec
  intro y z hz
  rw [map_mul,mul_eq_left]
  change X.form.q (l.val*z) / (X.form.q l * X.form.q z) = 1
  rw [X.isotropic _ (X.p.ker.mul_mem l.property hz),X.isotropic l l.property,
    X.isotropic z hz,one_mul,div_one]

def kernelMap : X.p.ker →* (B →* kˣ) :=
  MonoidHom.mk' (fun l => MonoidHom.mk' (X.pairing l) (by
    intro a b
    obtain ⟨x,rfl⟩ := X.surjective a
    obtain ⟨y,rfl⟩ := X.surjective b
    rw [← map_mul,X.pairing_apply,X.pairing_apply,X.pairing_apply]
    exact (bilinear (⟨X.form.q,X.form.inv,X.form.polar_mul⟩ : quadraticForms X.E kˣ) l).map_mul x y))
    (fun l m => MonoidHom.ext fun b =>
      X.form.polar_mul l m (X.surjective b).choose)

variable [IsAlgClosed k] [CharZero k]

def kernelEquiv : X.p.ker ≃* (B →* kˣ) := by
  refine MulEquiv.ofBijective X.kernelMap ((Nat.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · apply (injective_iff_map_eq_one _).mpr
    intro l h
    apply Subtype.ext
    apply X.metric
    intro x
    rw [← X.pairing_apply]
    exact DFunLike.congr_fun h (X.p x)
  · rw [X.card_ker,CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]

/-- The marked embedding of the character group. -/
def mark : (B →* kˣ) →* X.E := X.p.ker.subtype.comp X.kernelEquiv.symm.toMonoidHom

theorem mark_degree (χ : B →* kˣ) : X.p (X.mark χ) = 1 :=
  (X.kernelEquiv.symm χ).property

theorem mark_value (χ : B →* kˣ) (x : X.E) :
    polarization X.form.q (X.mark χ) x = χ (X.p x) :=
  (X.pairing_apply (X.kernelEquiv.symm χ) x).symm.trans
    (DFunLike.congr_fun (X.kernelEquiv.apply_symm_apply χ) (X.p x))

theorem mark_injective : Function.Injective X.mark :=
  Subtype.val_injective.comp X.kernelEquiv.symm.injective

theorem mark_range : X.mark.range = X.p.ker := by
  ext l
  exact ⟨by rintro ⟨χ,rfl⟩; exact X.mark_degree χ,fun hl =>
    ⟨X.kernelEquiv ⟨l,hl⟩,congrArg Subtype.val (X.kernelEquiv.symm_apply_apply ⟨l,hl⟩)⟩⟩

def fiber : Subgroup (X.E × Y.E) where
  carrier := {x | X.p x.1 = Y.p x.2}
  one_mem' := by change X.p 1 = Y.p 1; simp
  mul_mem' {x y} hx hy := by
    change X.p (x.1*y.1) = Y.p (x.2*y.2)
    rw [map_mul,map_mul,show X.p x.1 = Y.p x.2 from hx,show X.p y.1 = Y.p y.2 from hy]
  inv_mem' {x} hx := by
    change X.p x.1⁻¹ = Y.p x.2⁻¹
    rw [map_inv,map_inv,show X.p x.1 = Y.p x.2 from hx]

/-- The anti-diagonal of the two character markings. -/
def anti : (B →* kˣ) →* X.fiber Y :=
  MonoidHom.mk' (fun χ => ⟨(X.mark χ,Y.mark χ⁻¹),
    (X.mark_degree χ).trans (Y.mark_degree χ⁻¹).symm⟩)
    (fun χ ψ => Subtype.ext (Prod.ext (map_mul X.mark χ ψ)
      (by
        change Y.mark (χ * ψ)⁻¹ = Y.mark χ⁻¹ * Y.mark ψ⁻¹
        exact (congrArg Y.mark (mul_inv χ ψ)).trans (map_mul Y.mark _ _))))

/-- Orthogonality to the anti-diagonal cuts out the fiber product. -/
theorem mem_fiber_iff (a : X.E) (b : Y.E) :
    (a,b) ∈ X.fiber Y ↔ ∀ χ : B →* kˣ,
      polarization X.form.q (X.mark χ) a * polarization Y.form.q (Y.mark χ⁻¹) b = 1 := by
  change X.p a = Y.p b ↔ _
  simp only [X.mark_value,Y.mark_value,MonoidHom.inv_apply,← div_eq_mul_inv,div_eq_one]
  exact (CommGroup.forall_apply_eq_apply_iff B (M := k)).symm

/-- A metric quotient preserving the common degree contracts exactly
the anti-diagonal subgroup. -/
theorem contraction_kernel (Z : LagrangianExtension k B)
    (F : X.fiber Y →* Z.E) (sur : Function.Surjective F)
    (p : ∀ x, Z.p (F x) = X.p x.val.1)
    (q : ∀ x, Z.form.q (F x) = X.form.q x.val.1 * Y.form.q x.val.2) :
    F.ker = (X.anti Y).range := by
  have r (x y : X.fiber Y) : polarization Z.form.q (F x) (F y) =
      polarization X.form.q x.val.1 y.val.1 * polarization Y.form.q x.val.2 y.val.2 := by
    simp only [polarization,← map_mul,q,Subgroup.coe_mul,Prod.fst_mul,Prod.snd_mul]
    rw [div_mul_div_comm,mul_mul_mul_comm (X.form.q x.val.1) (Y.form.q x.val.2)]
  ext x
  constructor
  · intro h
    have e : F x = 1 := h
    have a : X.p x.val.1 = 1 := by rw [← p,e,map_one]
    have b : Y.p x.val.2 = 1 := (show X.p x.val.1 = Y.p x.val.2 from x.property).symm.trans a
    obtain ⟨χ,hχ⟩ := (show x.val.1 ∈ X.mark.range by rw [X.mark_range]; exact a)
    obtain ⟨ψ,hψ⟩ := (show x.val.2 ∈ Y.mark.range by rw [Y.mark_range]; exact b)
    have eq : ψ = χ⁻¹ := by
      apply MonoidHom.ext
      intro z
      obtain ⟨u,hu⟩ := X.surjective z
      obtain ⟨v,hv⟩ := Y.surjective z
      have t := r x ⟨(u,v),hu.trans hv.symm⟩
      change polarization Z.form.q (F x) _ =
        polarization X.form.q x.val.1 u * polarization Y.form.q x.val.2 v at t
      rw [← hχ,← hψ,X.mark_value,Y.mark_value,e,polarization,one_mul,
        Z.isotropic 1 Z.p.ker.one_mem,one_mul,div_self'] at t
      rw [hu,hv] at t
      exact eq_inv_of_mul_eq_one_right t.symm
    rw [eq] at hψ
    exact ⟨χ,Subtype.ext (Prod.ext hχ hψ)⟩
  · rintro ⟨χ,rfl⟩
    apply Z.metric
    intro z
    obtain ⟨y,rfl⟩ := sur z
    rw [r]
    exact (X.mem_fiber_iff Y _ _).mp y.property χ

end LagrangianExtension
end CatLib
