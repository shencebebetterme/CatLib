/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:54:04 +08:00
-/
module

public import CatLib.GroupTheory.PicardPairs

/-! # Boundary image when the radical splits

For a quadratic form pulled back along a split surjection to an odd-order
metric group, every isometry fixing the kernel pointwise is a boundary.
The shear part is a product of two lifts of inversion.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedPicard
open AbelianThreeCocycle
open scoped Classical
attribute [local instance] finiteCharacters
variable {G V k : Type*} [CommGroup G] [CommGroup V] [Field k]
    {q : quadraticForms G kˣ} {v : quadraticForms V kˣ}
    {p : G →* V} {s : V →* G}
    (pull : ∀ x, q.val x = v.val (p x)) (sec : Function.RightInverse s p)
    (nd : Function.Injective (bilinear v))

include pull in
theorem pull_bilinear (x y : G) : bilinear q x y = bilinear v (p x) (p y) := by
  change polar q.val x y = polar v.val (p x) (p y)
  simp only [polar,pull,map_mul]

include pull sec nd in
theorem pull_radical : (bilinear q).ker = p.ker := by
  ext x
  change bilinear q x = 1 ↔ p x = 1
  constructor
  · intro h
    apply nd
    rw [map_one]
    apply MonoidHom.ext
    intro y
    have t := DFunLike.congr_fun h (s y)
    rw [pull_bilinear pull,sec y] at t
    exact t
  · intro h
    apply MonoidHom.ext
    intro y
    rw [pull_bilinear pull,h,map_one]
    rfl

variable [Finite G] [Finite V] [IsAlgClosed k] [CharZero k]

include pull sec nd in
theorem lift_section (u : orthogonal v.val) :
    ∃ m : fixed q, ∀ x, (boundary q m).val x = x / s (p x / u.val (p x)) := by
  obtain ⟨g,rfl⟩ := (boundary_bijective nd).2 u
  let f := s.comp ((shift g).comp (MonoidHom.mk' (fun χ : G →* kˣ => χ.comp s)
    (fun _ _ => MonoidHom.ext fun _ => rfl)))
  have h : Admissible q f := by
    intro χ
    rw [pull,show p (f χ) = shift g (χ.comp s) from sec _]
    exact admissible g (χ.comp s)
  refine ⟨h.element,fun x => ?_⟩
  have e : (bilinear q x).comp s = bilinear v (p x) := by
    apply MonoidHom.ext
    intro y
    rw [MonoidHom.comp_apply,pull_bilinear pull,sec y]
  rw [boundary_apply,shift_element,boundary_apply,div_div_cancel]
  exact congrArg (fun ψ => x / s (shift g ψ)) e

include pull sec nd in
theorem lift_inversion :
    ∃ m : fixed q, ∀ x, (boundary q m).val x = x / s (p x * p x) := by
  let i : orthogonal v.val := ⟨MulEquiv.inv V, v.property.1⟩
  obtain ⟨m,e⟩ := lift_section pull sec nd i
  exact ⟨m,fun x => (e x).trans (by change x / s (p x / (p x)⁻¹) = _; rw [div_inv_eq_mul])⟩

include pull sec nd in
theorem shear (half : V →* V) (hh : ∀ x, half x * half x = x)
    (d : V →* G) (hd : ∀ x, p (d x) = 1) :
    ∃ m : fixed q, ∀ x, (boundary q m).val x = x * d (p x) := by
  let j := s * d.comp half
  have sj : Function.RightInverse j p := by
    intro x
    change p (s x * d (half x)) = x
    rw [map_mul,sec x,hd,mul_one]
  obtain ⟨m,u⟩ := lift_inversion pull sec nd
  obtain ⟨n,w⟩ := lift_inversion pull sj nd
  refine ⟨n*m,fun x => ?_⟩
  rw [map_mul]
  change (boundary q n).val ((boundary q m).val x) = _
  have t : p (x / s (p x * p x)) = (p x)⁻¹ := by
    rw [map_div,sec _,← div_div,div_self',one_div]
  rw [u,w,t,← mul_inv, map_inv,div_inv_eq_mul]
  change x / s (p x * p x) * (s (p x * p x) * d (half (p x * p x))) = _
  rw [map_mul half,hh,← mul_assoc,div_mul_cancel]

include pull sec nd in
/-- For a split quotient of odd order the cokernel acts faithfully on
the radical. No condition on the order of the radical is needed. -/
theorem split_image (odd : Odd (Nat.card V)) (g : orthogonal q.val) :
    g ∈ (boundary q).range ↔ ∀ x ∈ p.ker, g.val x = x := by
  constructor
  · rintro ⟨m,rfl⟩ x hx
    exact fixes_radical m x (show x ∈ (bilinear q).ker by rw [pull_radical pull sec nd]; exact hx)
  intro hg
  let u := p.comp (g.val.toMonoidHom.comp s)
  have eu (x : V) : u x = p (g.val (s x)) := rfl
  have inj : Function.Injective u := by
    apply (injective_iff_map_eq_one _).mpr
    intro x e
    have h := g.val.injective (hg (g.val (s x)) e)
    exact (sec x).symm.trans ((congrArg p h.symm).trans e)
  let U : orthogonal v.val :=
    ⟨MulEquiv.ofBijective u (Finite.injective_iff_bijective.mp inj),fun x =>
      (pull _).symm.trans ((g.property (s x)).trans ((pull _).trans (congrArg v.val (sec x))))⟩
  let d := (g.val.toMonoidHom.comp s) / s.comp u
  have hd (x : V) : p (d x) = 1 := by
    change p (g.val (s x) / s (u x)) = 1
    rw [map_div,sec _,← eu,div_self']
  obtain ⟨n,hn⟩ := odd
  let half := powMonoidHom (α := V) (n+1)
  have hh (x : V) : half x * half x = x := by
    change x^(n+1) * x^(n+1) = x
    rw [← pow_add,show n+1+(n+1) = Nat.card V+1 by omega,pow_succ,pow_card_eq_one',one_mul]
  obtain ⟨m,em⟩ := shear pull sec nd half hh d hd
  obtain ⟨l,el⟩ := lift_section pull sec nd U
  refine ⟨l*m,Subtype.ext (MulEquiv.ext fun x => ?_)⟩
  rw [map_mul]
  change (boundary q l).val ((boundary q m).val x) = _
  rw [em,el,map_mul p,hd,mul_one,map_div s]
  have r := hg (x / s (p x)) (show p (x / s (p x)) = 1 by rw [map_div,sec _,div_self'])
  rw [map_div] at r
  change x * (g.val (s (p x)) / s (u (p x))) / (s (p x) / s (u (p x))) = _
  rw [← mul_div_assoc,div_div_div_cancel_right,mul_comm,mul_div_assoc,← r,mul_div_cancel]

end CatLib.PointedPicard
