/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:52:16 +08:00
-/
import integrations.gln.BraidPermutation

/-! # Restricting the action to all colored covers

A subgroup containing pure braids is the inverse image of its permutation
group. This remains true after completion. Restrict the action there,
keeping the conjugacy statement for every marked disk.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open ArtinBraid BraidPadding External.Companion
open PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open PadicSections.GrothendieckTeichmullerTheory.K

theorem completed_range {G F : Type} [Group G] [Group F] (π : G →* F)
    (H : Subgroup G) (h : π.ker ≤ H) (ε : Hat G →* F)
    (c : ∀ W : Set F, IsClosed (ε ⁻¹' W)) (e : ∀ x, ε (Hat.of x) = π x) (x : Hat G) :
    x ∈ Set.range (Hat.map H.subtype) ↔ ε x ∈ H.map π := by
  let i := Hat.map H.subtype
  have g (b : H) : i (Hat.of b) = Hat.of b.val := Hat.lift_of _ b
  have eq (a : G) : ε (Hat.of a) ∈ H.map π ↔ a ∈ H := by
    rw [e,← Subgroup.mem_comap,Subgroup.comap_map_eq_self h]
  constructor
  · rintro ⟨b,rfl⟩
    refine hat_ind ((c (H.map π)).preimage i.continuous) (fun a => ?_) b
    change ε (i (Hat.of a)) ∈ H.map π
    rw [g,eq]
    exact a.property
  have o : IsOpen {x | ε x ∈ H.map π} :=
    isClosed_compl_iff.mp (c ((H.map π : Set F)ᶜ))
  refine hat_ind (isClosed_imp o (isCompact_range i.continuous).isClosed) (fun a ha => ?_) x
  exact ⟨Hat.of (⟨a,(eq a).mp ha⟩ : H),g _⟩

theorem restrict {P R : Type} [Group P] [Group R] [TopologicalSpace P] [TopologicalSpace R]
    [CompactSpace P] [T2Space P] [T2Space R] (i : P →ₜ* R) (inj : Function.Injective i)
    (u : R →ₜ* R) (b : Function.Bijective u)
    (h : ∀ x, u x ∈ Set.range i ↔ x ∈ Set.range i) :
    ∃ v : P ≃ₜ* P, ∀ x, i (v x) = u (i x) := by
  choose v e using fun x => (h _).mpr (Set.mem_range_self x)
  have mul (x y) : v (x*y) = v x*v y := by
    apply inj
    rw [e,map_mul i,map_mul u,map_mul i,e,e]
  have bij : Function.Bijective v := by
    constructor
    · intro x y hxy
      exact inj (b.1 (by rw [← e,← e,hxy]))
    intro y
    obtain ⟨z,hz⟩ := b.2 (i y)
    obtain ⟨x,rfl⟩ := (h z).mp ⟨y,hz.symm⟩
    exact ⟨x,inj ((e x).trans hz)⟩
  let w := MulEquiv.ofBijective (MonoidHom.mk' v mul) bij
  have cv : Continuous w.toEquiv := by
    apply (i.continuous.isClosedEmbedding inj).isInducing.continuous_iff.mpr
    change Continuous (i ∘ w.toEquiv)
    rw [show i ∘ w.toEquiv = u ∘ i from funext e]
    exact u.continuous.comp i.continuous
  exact ⟨⟨w,cv,cv.continuous_symm_of_equiv_compact_to_t2⟩,e⟩

variable {n : ℕ} {m : ProfiniteInt₃} {f : F2}

def Restricts (m : ProfiniteInt₃) (f : F2) (H : Subgroup (GroupOn n))
    (v : Hat H ≃ₜ* Hat H) : Prop :=
  ∃ u : Whole n →ₜ* Whole n, Acts m f u ∧
    ∀ x, Hat.map H.subtype (v x) = u (Hat.map H.subtype x)

theorem on_cover (H : Subgroup (GroupOn n)) (h : (endpointPerm n).ker ≤ H)
    (a : IsGrothendieckTeichmullerPair m f) :
    ∃ v : Hat H ≃ₜ* Hat H, Restricts m f H v ∧ ∀ x ∈ Sphere.twists H,
      ∃ b, v (Hat.of x) = b * lp (Hat.of x) m * b⁻¹ := by
  obtain ⟨u,ε,bij,acts,c,e,perm,disks⟩ := permutation_action n a
  let i := Hat.map H.subtype
  have inj : Function.Injective i := by
    apply P1.p1_all.lex H _ _ H.subtype_injective
    left
    rw [Subgroup.range_subtype]
    exact Subgroup.finiteIndex_of_le h
  have r := completed_range _ H h ε c e
  obtain ⟨v,hv⟩ := restrict i inj u bij (fun x => by rw [r,r,perm])
  refine ⟨v,⟨u,acts,hv⟩,fun x hx => ?_⟩
  obtain ⟨b,pb,hb⟩ := disks x.val hx
  obtain ⟨t,rfl⟩ := (r b).mpr (by rw [pb]; exact Subgroup.one_mem _)
  refine ⟨t,inj ?_⟩
  rw [hv,map_mul i,map_mul i,map_inv i,lp_map,show i (Hat.of x) = Hat.of x.val from
    Hat.lift_of _ x]
  exact hb

end CatLib.Frobenius.Gln.Braids
