module

public import CatLib.FusionCategory.Frobenius.OrderedForms
public import CatLib.FusionCategory.Frobenius.ChamberCancellation

/-! # Recovering the colored period test from the ordered chamber -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open Sphere Boundary Disk Disk.Cuts groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {J : Type*} {n r : ℕ} {w : Fin n → J} {V : Type} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (Colored r w) V} {a : Chart n} {s x y : Diagonal}

local notation "q" => chartMap r w a.braid

theorem OnEdge.transport {S : FourForms V r}
    {ω : Integral (pull (Rep.of σ) (chartMap r w a.braid)) Flag} (e : Edge s x y)
    (h : OnEdge S (σ.comp (chartMap r w a.braid)) a.packets ω e)
    (f : Ordered r 4 →* Colored r w) (sf : (pull (Rep.of σ) f).ρ.IsSemisimpleRepresentation)
    (g : Colored r w) (h₀ : g * turn r w a x = f (Four.zero r) * g)
    (h₁ : g * turn r w a y = f (Four.one r) * g) (b : cocycles₁ (Rep.of σ)) :
    σ g (ω.segment {s,x} {s,y} (restrict b (chartMap r w a.braid))) =
      (S.form _ sf).value (restrict b f) := by
  obtain ⟨ss,he⟩ := h.restrict_value
  rw [he]
  let k := (q).comp (a.packets.edge r e)
  have hk : (MulAut.conj g).toMonoidHom.comp k = f := by
    apply Four.hom_ext
    · change g * q (a.packets.edge r e (Four.zero r)) * g⁻¹ = _
      rw [(a.packets.endpoints r e).1]
      exact mul_inv_eq_iff_eq_mul.mpr h₀
    · change g * q (a.packets.edge r e (Four.one r)) * g⁻¹ = _
      rw [(a.packets.endpoints r e).2]
      exact mul_inv_eq_iff_eq_mul.mpr h₁
  have comm (j) : g * k j = f j * g := mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun hk j)
  have lin (j) (v : V) : σ g (σ (k j) v) = σ (f j) (σ g v) := by
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,comm]
  have aff (j) : σ g (b (k j)) - b (f j) = σ (f j) (b g) - b g := by
    have eq := congrArg (fun z => b z) (comm j)
    rw [(mem_cocycles₁_iff b).mp b.2,(mem_cocycles₁_iff b).mp b.2] at eq
    rw [← add_sub_cancel_right (σ g _) (b g),eq]
    abel
  exact S.flat _ _ ss sf (σ g) lin (restrict b k) (restrict b f) ⟨b g,aff⟩ false true 1

variable [Fintype J] {I : Type} [Fintype I] {τ : I ≃ J}
    {N : Normalizations τ σ} {S : FourForms (Module.Dual ℂ V) r}

theorem Adapted.read_ordered {ss : SliceSemisimple τ σ} (H : Adapted τ σ (S.sections σ.dual) ss N)
    {ω : Integral (pull (Rep.of σ.dual) (chartMap r w a.braid)) Flag}
    (e : Edge s x y) (h : OnEdge S (σ.dual.comp (chartMap r w a.braid)) a.packets ω e)
    {b : cocycles₁ (Rep.of σ.dual)} {z : V} {t : ℂ}
    (ht : Reads τ σ N b z (turn r w a x) (turn r w a y) t) :
    t = ω.segment {s,x} {s,y} (restrict b (chartMap r w a.braid)) z := by
  obtain ⟨p,g,h₀,h₁,rfl⟩ := ht
  have eq := OnEdge.transport (σ := σ.dual) (a := a) e h (p.loop τ) (ss _ _ _ _ p.active)
    g h₀ h₁ b
  have he := LinearMap.congr_fun eq (σ g z)
  change ω.segment {s,x} {s,y} (restrict b q) (σ g⁻¹ (σ g z)) = _ at he
  rw [Representation.inv_self_apply] at he
  rw [H]
  exact he.symm

open Polygon

theorem five_of_ordered [FiniteDimensional ℂ V] (hn : 5 ≤ n) (hr : 0 < r)
    (h : External.OrderedForms) (semi : Semisimple (Rep.of σ.dual))
    (τ : I ≃ J) : FivePeriods τ σ := by
  let : FiniteDimensional ℂ (Rep.of σ.dual) := inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ V))
  obtain ⟨S,forms⟩ := h r hr (Module.Dual ℂ V)
  have ss := semi.slices τ σ
  obtain ⟨M,hM⟩ := adapt τ σ (S.sections σ.dual) ss hr
  intro b
  refine ⟨M,hM.reversible hr,?_⟩
  intro g i j k l hi hj hk hl hL _ z t0 t1 t2 t3 t4 h0 h1 h2 h3 h4
  let c := chart g i j k l hi hj hk hl hL
  obtain ⟨ω,ho⟩ := forms hn _ (chartMap_semisimple r w g semi.ordered) c.packets
  rw [hM.read_ordered (a := c) side0 (ho _) h0,hM.read_ordered (a := c) side1 (ho _) h1,
    hM.read_ordered (a := c) side2 (ho _) h2,hM.read_ordered (a := c) side3 (ho _) h3,
    hM.read_ordered (a := c) side4 (ho _) h4]
  exact LinearMap.congr_fun (cancel ω (restrict b (chartMap r w g))) z

end CatLib.Frobenius.Hodge
