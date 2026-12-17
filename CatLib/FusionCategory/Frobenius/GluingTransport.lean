/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:48:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChamberSection
public import CatLib.FusionCategory.Frobenius.FivePeriods

/-! # Restriction to a four-point component in the original fiber -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open ArtinBraid ColoredBraid groupCohomology Boundary Sphere Disk
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n r : ℕ} {w : Fin n → I}
    (A : Rep.{0} ℂ (Colored r w))



variable {A} {a : Chart n} {S : Sections A r} {ω : Integral A Flag}

theorem Gluing.transport (h : Gluing A S a ω) {s x y : Diagonal} (e : Edge s x y)
    (f : Ordered r 4 →* Colored r w) (sf : (pull A f).ρ.IsSemisimpleRepresentation)
    (g : Colored r w) (h₀ : g * turn r w a x = f (Four.zero r) * g)
    (h₁ : g * turn r w a y = f (Four.one r) * g) (b : cocycles₁ A) :
    A.ρ g (ω.segment {s,x} {s,y} b) = (S.form f sf).value (restrict b f) := by
  obtain ⟨F,grp,fin,ι,hx,hy,forms⟩ := h s x y e
  obtain ⟨H⟩ := forms f sf
  let k := (MulAut.conj g).toMonoidHom.comp (ι.comp (MonoidHom.inr F _))
  have hk : k = f := by
    apply Four.hom_ext
    · change g * ι (1,Four.zero r) * g⁻¹ = _
      rw [hx,h₀,mul_inv_cancel_right]
    · change g * ι (1,Four.one r) * g⁻¹ = _
      rw [hy,h₁,mul_inv_cancel_right]
  have comm (j) : g * ι (1,j) = f j * g :=
    mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun hk j)
  refine H.compare b (restrict b f) (A.ρ g) ?_ (b g) ?_ false true
  · intro j v
    change A.ρ g (A.ρ (ι (1,j)) v) = A.ρ (f j) (A.ρ g v)
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,comm]
  · intro j
    have eq := congrArg (fun x => b x) (comm j)
    rw [(mem_cocycles₁_iff b).mp b.2,(mem_cocycles₁_iff b).mp b.2] at eq
    change A.ρ g (b (ι (1,j))) - b (f j) = A.ρ (f j) (b g) - b g
    rw [← add_sub_cancel_right (A.ρ g _) (b g),eq]
    abel

end CatLib.Frobenius.Hodge
