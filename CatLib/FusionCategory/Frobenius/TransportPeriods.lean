/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:11:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimultaneousPotentials
public import CatLib.FusionCategory.Frobenius.AdaptedSection
public import CatLib.FusionCategory.Frobenius.CutSlices

/-! # Changing the marking of four-point periods -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology ArtinBraid ColoredBraid Disk
variable {n a b c d i j r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {I : Type} {J : Type*} {w : Fin n → J}

variable {S : Hodge.FourForms V r}

section
variable {G H : Type} [Group G] [Group H] {τ : Representation ℂ H V}
    {q : cocycles₁ (Rep.of τ)} {X Y : H} {v : V}

theorem View.push (p : G →* H) {x y : G}
    (h : View S (τ.comp p) (restrict q p) x y v) :
    View S τ q (p x) (p y) v := by
  obtain ⟨l,rfl,rfl,s,e⟩ := h
  exact ⟨p.comp l,rfl,rfl,s,e⟩

theorem View.read (u : View S τ q X Y v) (p : Ordered r 4 →* H)
    (sp : Representation.IsSemisimpleRepresentation (τ.comp p))
    (g : H) (x : g * X = p (Four.zero r) * g) (y : g * Y = p (Four.one r) * g) :
    τ g v = (S.form _ sp).value (restrict q p) := by
  obtain ⟨l,rfl,rfl,sl,rfl⟩ := u
  have e : (MulAut.conj g).toMonoidHom.comp l = p := by
    apply Four.hom_ext
    · change g * l (Four.zero r) * g⁻¹ = _
      rw [x,mul_inv_cancel_right]
    · change g * l (Four.one r) * g⁻¹ = _
      rw [y,mul_inv_cancel_right]
  have m (j) : g * l j = p j * g := mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun e j)
  refine S.flat _ _ sl sp (τ g) ?_ (restrict q l) (restrict q p) ⟨q g,?_⟩ false true 1
  · intro j t
    change τ g (τ (l j) t) = τ (p j) (τ g t)
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,m]
  · intro j
    have h := congrArg (fun z => q z) (m j)
    rw [(mem_cocycles₁_iff q).mp q.2,(mem_cocycles₁_iff q).mp q.2] at h
    change τ g (q (l j)) - q (p j) = τ (p j) (q g) - q g
    rw [← add_sub_cancel_right (τ g _) (q g),h]
    abel

theorem View.semi (u : View S τ q X Y v) (p : Ordered r 4 →* H)
    (x : p (Four.zero r) = X) (y : p (Four.one r) = Y) :
    Representation.IsSemisimpleRepresentation (τ.comp p) := by
  obtain ⟨l,rfl,rfl,s,_⟩ := u
  rwa [Four.hom_ext x y]

end

variable [Fintype I] [Fintype J] {e : I ≃ J}
    {σ : Representation ℂ (Colored r w) V}
    {S' : Hodge.FourForms (Module.Dual ℂ V) r} {ss : SliceSemisimple e σ}
    {N : Normalizations e σ} {q : cocycles₁ (Rep.of σ.dual)}

theorem View.period {X Y : Colored r w} {v : Module.Dual ℂ V}
    (u : View S' σ.dual q X Y v) (h : Hodge.Adapted e σ (S'.sections σ.dual) ss N)
    {z : V} {t : ℂ} (b : Reads e σ N q z X Y t) : t = v z := by
  obtain ⟨p,g,x,y,rfl⟩ := b
  have m := u.read (p.loop e) (ss _ _ _ _ p.active) g x y
  have k := LinearMap.congr_fun m (σ g z)
  change v (σ g⁻¹ (σ g z)) = _ at k
  rw [Representation.inv_self_apply] at k
  rw [h]
  exact k.symm

end Association

end CatLib.Frobenius.Growth
