/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:11:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializationMap

/-! # Prime-to-characteristic comparison after base change

Preservation of prime-to-q covers after passage to finite covers
implies that the specialization kernel has no nontrivial prime-to-q
quotient. Indeed a quotient of the kernel extends to a quotient of
an open subgroup containing the kernel. This version suffices for
cohomology with any continuous coefficients of characteristic zero
at a place away from q.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set Filter Topology

variable {P B : Type} [Group P] [Group B] [TopologicalSpace P] {q : ℕ} {s : P →* B}

/-- Prime-to-q quotients descend after every finite cover of the
special fiber. An open subgroup containing the kernel is the inverse
image of the group of such a cover. -/
def OnCovers (q : ℕ) (s : P →* B) : Prop :=
  ∀ (U : Subgroup P), IsOpen (U : Set P) → s.ker ≤ U →
    ∀ (D : Type) [Group D], ¬q ∣ Nat.card D → ∀ (f : U →* D),
      IsOpen (f.ker : Set U) → (s.comp U.subtype).ker ≤ f.ker

variable [IsTopologicalGroup P]

private theorem open_kernel {U : Subgroup P} (H : OpenNormalSubgroup P) {D : Type}
    [Group D] {f : U →* D} (h : ∀ x : U, x.val ∈ H → f x = 1) : IsOpen (f.ker : Set U) :=
  Subgroup.isOpen_mono (H₁ := H.toSubgroup.comap U.subtype) (fun x hx => h x hx)
    (H.isOpen.preimage continuous_subtype_val)

theorem OnCovers.retains (h : OnCovers q s) : RetainsPrimeTo q s := by
  intro N prime x hx
  let f := (QuotientGroup.mk' N.toSubgroup).comp (⊤ : Subgroup P).subtype
  have op : IsOpen (f.ker : Set (⊤ : Subgroup P)) :=
    open_kernel N fun _ m => (QuotientGroup.eq_one_iff _).mpr m
  exact (QuotientGroup.eq_one_iff _).mp
    (show f ⟨x,Subgroup.mem_top _⟩ = 1 from
      h ⊤ isOpen_univ le_top _ prime f op (x := ⟨x,Subgroup.mem_top _⟩) hx)

variable [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]

/-- A continuous finite quotient of a subgroup extends to an open
neighborhood subgroup. The subgroup need not itself be open. -/
theorem extend_finite_quotient (K : Subgroup P) (N : OpenNormalSubgroup K) :
    ∃ (U : Subgroup P), IsOpen (U : Set P) ∧ ∃ (e : K ≤ U)
      (f : U →* (K ⧸ N.toSubgroup)), IsOpen (f.ker : Set U) ∧
        ∀ x : K, f ⟨x,e x.property⟩ = (x : K ⧸ N.toSubgroup) := by
  obtain ⟨W,op,eq⟩ := isOpen_induced_iff.mp N.isOpen
  have one : (1 : P) ∈ W := show (1 : K) ∈ Subtype.val ⁻¹' W by
    rw [eq]; exact N.one_mem
  obtain ⟨H,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  let π := QuotientGroup.mk' H.toSubgroup
  let a := π.comp K.subtype
  let U := a.range.comap π
  have inc : H.toSubgroup ≤ U := by
    intro x hx
    change π x ∈ a.range
    rw [show π x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact a.range.one_mem
  have e : K ≤ U := fun x hx => ⟨⟨x,hx⟩,rfl⟩
  let b : U →* a.range := (π.comp U.subtype).codRestrict a.range (fun x => x.property)
  let g := QuotientGroup.mk' N.toSubgroup
  have le : a.rangeRestrict.ker ≤ g.ker := by
    intro x hx
    apply (QuotientGroup.eq_one_iff _).mpr
    change x ∈ (N.toOpenSubgroup : Set K)
    rw [← eq]
    apply sub
    exact (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val (show a.rangeRestrict x = 1 from hx))
  let d := a.rangeRestrict.liftOfSurjective a.rangeRestrict_surjective ⟨g,le⟩
  refine ⟨U,Subgroup.isOpen_mono inc H.isOpen,e,d.comp b,open_kernel H ?_,?_⟩
  · intro x hx
    have z : b x = 1 := Subtype.ext ((QuotientGroup.eq_one_iff _).mpr hx)
    rw [MonoidHom.comp_apply,z,map_one]
  intro x
  exact MonoidHom.liftOfRightInverse_comp_apply a.rangeRestrict _
    (Function.rightInverse_surjInv a.rangeRestrict_surjective) ⟨g,le⟩ x

theorem OnCovers.kernel (h : OnCovers q s) : RetainsPrimeTo q (1 : s.ker →* Unit) := by
  intro N prime x _
  obtain ⟨U,op,e,f,o,r⟩ := extend_finite_quotient s.ker N
  apply (QuotientGroup.eq_one_iff _).mp
  rw [← r x]
  exact h U op e _ prime f o (x := ⟨x,e x.property⟩) x.property

variable [TopologicalSpace B] [T2Space B]

theorem OnCovers.ker_le (h : OnCovers q s) (c : Continuous s) (prime : q.Prime)
    (T : Subgroup P) [T.Normal] (closed : IsClosed (T : Set P))
    (kill : ∀ x ∈ s.ker, Primary q x → x ∈ T) : s.ker ≤ T := by
  have z : IsClosed (s.ker : Set P) := isClosed_eq c continuous_const
  have : CompactSpace s.ker := isCompact_iff_compactSpace.mp z.isCompact
  have le := h.kernel.ker_le prime (T.comap s.ker.subtype)
    (closed.preimage continuous_subtype_val) (fun x hx =>
      kill x x.property ((continuous_subtype_val.tendsto 1).comp hx))
  intro x hx
  exact le (show (⟨x,hx⟩ : s.ker) ∈ (1 : s.ker →* Unit).ker from rfl)

open groupCohomology

theorem OnCovers.cocycle (h : OnCovers q s) (u : Comparison q s)
    {p : ℕ} [Fact p.Prime] (hq : p.Coprime q) {κ : ℂ ≃+* PadicAlgCl p}
    {V : Type} [AddCommGroup V] [Module ℂ V] {α : Representation ℂ B V}
    (c : PlaceContinuous κ.toRingHom α)
    (b : cocycles₁ (Rep.of (pull α s)))
    (cb : PlaceContinuous κ.toRingHom (fun x => (b x : V))) :
    ∃ a : cocycles₁ (Rep.of α), PlaceContinuous κ.toRingHom (fun y => (a y : V)) ∧
      ∀ x, a (s x) = b x := by
  apply u.cocycle_of_ker b cb
  apply h.ker_le u.cont u.prime
  · exact ((c.comp u.cont).closed_equal (.const 1)).inter (cb.closed_equal (.const 0))
  intro x hx hp
  have triv : pull α s x = 1 := (congrArg α (show s x = 1 from hx)).trans (map_one α)
  exact ⟨triv,primary_cocycle_zero hq b cb x hp triv⟩

end CatLib.Frobenius.External.Companion
