/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:35:06 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.Labels

/-! # The two points on a split Klein support -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.Grassmannian
open CategoryTheory FusionCenter DoubleTriple SubgroupDatum ScalarCocycle
open scoped IsMulCommutative Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
variable {G k : Type} [Group G] [Fintype G] [Field k] [IsAlgClosed k] [CharZero k]
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "S₀" => canonicalCopy (𝕜 := k) G
local notation "h₀" => trivialTwist k G
local notation "w" => (fun _ _ _ : G => (1 : kˣ))
local notation "O" => representationOrbit (𝕜 := k) G
local notation "S" => MulAction.stabilizer (BraidedAutEquivClass k (Center (Untwisted k G))) (Subtype.val (canonicalCopy (𝕜 := k) G))

structure Klein (k : Type) [Field k] (H : Subgroup G) : Prop where
  basis : ∃ a ∈ H, ∃ b ∈ H, Detects k a b ∧
    ∀ u, u ∈ H ↔ u=1 ∨ u=a ∨ u=b ∨ u=a*b

namespace Klein
variable {H : Subgroup G} (h : Klein k H)
include h

omit [Fintype G] [IsAlgClosed k] [CharZero k] in
theorem card : Nat.card (ScalarH2 G kˣ) = 2 := by
  obtain ⟨_,_,_,_,t,_⟩ := h.basis
  exact t.card

theorem point [H.Normal] [IsMulCommutative H] (d : TwoFactors.Projection H) :
    ∃ s : O, label s = diagonal kˣ H := by
  obtain ⟨a,ha,b,hb,t,l⟩ := h.basis
  obtain ⟨j,ne⟩ := t.witness
  have all (x : H) : x=1 ∨ x=⟨a,ha⟩ ∨ x=⟨b,hb⟩ ∨ x=⟨a,ha⟩*⟨b,hb⟩ := by
    rcases (l x).mp x.property with e|e|e|e
    · exact .inl (Subtype.ext e)
    · exact .inr (.inl (Subtype.ext e))
    · exact .inr (.inr (.inl (Subtype.ext e)))
    · exact .inr (.inr (.inr (Subtype.ext e)))
  obtain ⟨u,e⟩ := d.klein j all ne
  exact ⟨u • (show O from S₀),label_eq _ (diagonal_alternating _ _) e⟩

theorem toggle {s : O} (e : (label s).K = H)
    {j : scalarCocycles G kˣ} (ne : classes _ _ j ≠ 1) :
    (label (inductionClass (1 : MulAut G) j • s)).K = H ∧ inductionClass (1 : MulAut G) j • s ≠ s := by
  obtain ⟨a,ha,b,hb,t,l⟩ := h.basis
  have u := induce (1 : MulAut G) j s
  have eq : (label (inductionClass (1 : MulAut G) j • s)).K = H :=
    (Subgroup.ext fun x => u.1 x).trans e
  refine ⟨eq,fun same => ne (t.trivial j ?_)⟩
  have d := u.2 a (eq.symm ▸ ha) b (eq.symm ▸ hb)
  rw [same,MulAut.one_apply,MulAut.one_apply] at d
  exact div_eq_one.mp (mul_right_cancel (d.symm.trans (one_mul _).symm))

theorem two {s t r : O} (hs : (label s).K = H) (ht : (label t).K = H)
    (hr : (label r).K = H) (st : s ≠ t) : r=s ∨ r=t := by
  obtain ⟨a,ha,b,hb,m,l⟩ := h.basis
  have eq {u v : O} (hu : (label u).K = H) (hv : (label v).K = H)
      (d : (label u).B a b = (label v).B a b) : u = v := by
    apply injective
    exact (alt u).ext_two (alt v) (hu.trans hv.symm) (hu.symm ▸ ha) (hu.symm ▸ hb)
      (fun x hx => (l x).mp (hu ▸ hx)) d
  have ns := mt (eq hs ht) st
  have choice {u : O} (hu : (label u).K = H) :
      (label u).B a b = 1 ∨ (label u).B a b = -1 :=
    (alt u).sign (hu.symm ▸ ha) (hu.symm ▸ hb) m.sq
  refine Or.imp (eq hr hs) (eq hr ht) ?_
  rcases choice hr with p|p <;> rcases choice hs with q|q <;>
    rcases choice ht with z|z <;> first | exact Or.inl (p.trans q.symm) | exact Or.inr (p.trans z.symm) | exact (ns (q.trans z.symm)).elim

theorem move {s t : O} (hs : (label s).K = H) (ht : (label t).K = H) :
    ∃ u : A, u ∈ S ∧ u • s = t := by
  obtain ⟨a,ha,b,hb,d,l⟩ := h.basis
  obtain ⟨j,n⟩ := d.witness
  obtain ⟨e,f⟩ := h.toggle hs (mt (symmetric_of_one j d.comm) n)
  rcases h.two hs e ht (Ne.symm f) with rfl|rfl
  · exact ⟨1,Subgroup.one_mem _,one_smul _ _⟩
  exact ⟨inductionClass (1 : MulAut G) j,(mem_stabilizer_iff_parameters _).mpr ⟨1,j,rfl⟩,rfl⟩

end Klein
end CatLib.TwistedGradedVec.Grassmannian