/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:33:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairGeneration
public import CatLib.FusionCategory.Frobenius.PairSheets

/-! # Restriction to the sheet of the given coloring

The two generators preserve this sheet. Generation allows us to
restrict the action to it, and every local order divides the order
of the corresponding permutation on all three sheets.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Three
open ArtinBraid ColoredBraid Disk Disk.Intervals Sphere BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Sheets

variable {G D L : Type} [Group G]

private theorem restrict_action (f : G →* Equiv.Perm L) (j : D → L) (inj : Function.Injective j)
    {x y : G} (gen : ∀ K : Subgroup G, x ∈ K → y ∈ K → ⊤ ≤ K)
    (X Y : Equiv.Perm D) (u : ∀ t, f x (j t) = j (X t)) (v : ∀ t, f y (j t) = j (Y t)) :
    ∃ F : G →* Equiv.Perm D, F x = X ∧ F y = Y ∧ ∀ g, f g = 1 → F g = 1 := by
  let K : Subgroup G := {
    carrier := {g | ∃ e : Equiv.Perm D, ∀ t, f g (j t) = j (e t)}
    one_mem' := ⟨1,fun t => by rw [map_one]; rfl⟩
    mul_mem' := by
      rintro a b ⟨p,hp⟩ ⟨q,hq⟩
      exact ⟨p*q,fun t => by rw [map_mul,Equiv.Perm.mul_apply,hq,hp]; rfl⟩
    inv_mem' := by
      rintro a ⟨p,hp⟩
      refine ⟨p⁻¹,fun t => ?_⟩
      apply (f a).injective
      rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,hp]
      exact congrArg j (p.apply_symm_apply t).symm }
  have all := gen K ⟨X,u⟩ ⟨Y,v⟩
  have ex (g : G) : ∃ e : Equiv.Perm D, ∀ t, f g (j t) = j (e t) := all (Subgroup.mem_top g)
  choose e h using ex
  have unique (g) (p : Equiv.Perm D) (a : ∀ t, f g (j t) = j (p t)) : e g = p :=
    Equiv.ext fun t => inj ((h g t).symm.trans (a t))
  let F : G →* Equiv.Perm D := {
    toFun := e
    map_one' := unique 1 1 fun t => by rw [map_one]; rfl
    map_mul' := fun a b => unique _ _ fun t => by rw [map_mul,Equiv.Perm.mul_apply,h,h]; rfl }
  exact ⟨F,unique _ _ u,unique _ _ v,fun g k => unique _ _ fun t => by rw [k]; rfl⟩

theorem pair_lift {I : Type*} {w : Fin 3 → I} (diff : ¬ ∀ i j, w i = w j) (t : GroupOn 3)
    {x y : stabilizer w} (hx : x.val = MulAut.conj t (a^2)) (hy : y.val = MulAut.conj t b)
    {r : ℕ} (X Y : Equiv.Perm D) (u : X^r = 1) (v : Y^r = 1)
    (p : (X*Y)^2 = 1) :
    ∃ F : stabilizer w →* Equiv.Perm D, F x = X ∧ F y = Y ∧ F (total w) = 1 ∧
      ∀ g ∈ twists (stabilizer w), F g ^ r = 1 := by
  obtain ⟨f,fx,fy,fc,fp⟩ := realize X Y u v p
  let σ := (MulAut.conj t).symm.toMonoidHom.comp (stabilizer w).subtype
  have a' : σ x = a^2 := by
    change (MulAut.conj t).symm x.val = _
    rw [hx,MulEquiv.symm_apply_apply]
  have b' : σ y = b := by
    change (MulAut.conj t).symm y.val = _
    rw [hy,MulEquiv.symm_apply_apply]
  have z : σ (total w) = fullTwist 3 := by
    change t⁻¹ * fullTwist 3 * t = _
    rw [← (full_central _).eq,mul_assoc,inv_mul_cancel,mul_one]
  obtain ⟨F,h,k,l⟩ := restrict_action (f.comp σ) (fun d => ((2 : Fin 3),d))
    (fun _ _ e => congrArg Prod.snd e) (pair_generate diff t hx hy) X Y
    (by rw [MonoidHom.comp_apply,a']; exact fx) (by rw [MonoidHom.comp_apply,b']; exact fy)
  refine ⟨F,h,k,l _ (by rw [MonoidHom.comp_apply,z,fc]),?_⟩
  intro g hg
  have d : DiskTwist (σ g) := by
    have e := (show DiskTwist g.val from hg).conjugate t⁻¹
    rw [inv_inv] at e
    exact e
  rw [← map_pow]
  apply l
  rw [map_pow,MonoidHom.comp_apply]
  exact Three.disk_order f fc fp d

theorem pair_action {I : Type*} {w : Fin 3 → I} (diff : ¬ ∀ i j, w i = w j) (t : GroupOn 3)
    {x y : stabilizer w} (hx : x.val = MulAut.conj t (a^2)) (hy : y.val = MulAut.conj t b)
    {r : ℕ} (hr : 0 < r) (X Y : Equiv.Perm D) (u : X^r = 1) (v : Y^r = 1)
    (p : (X*Y)^2 = 1) :
    ∃ F : stabilizer w →* Equiv.Perm D, F x = X ∧ F y = Y ∧ F (total w) = 1 ∧
      ∀ g ∈ twists (stabilizer w), IsOfFinOrder (F g) := by
  obtain ⟨F,a,b,c,d⟩ := pair_lift diff t hx hy X Y u v p
  exact ⟨F,a,b,c,fun g hg => isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,d g hg⟩⟩

end Sheets

end CatLib.Frobenius.External.Three
