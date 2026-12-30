/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:42:05 +08:00
-/
import integrations.gln.CohomologyTower
import integrations.gln.Density
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import CatLib.FusionCategory.Frobenius.ArithmeticKernel

/-! # Chebotarev in the geometric tower

The first stage has dense Frobenius images by procyclicity or Chebotarev. Each
vertical curve above a test in the base gives the entire fiber over it
in the closure. This gives density on the open space itself.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Set PadicSections PadicSections.G
open PadicSections.G.PurityGeneralLinear HE HR FunctionFieldLanglands
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {M B Q A U : ProfiniteGrp.{0}} {p q : ℕ}
  {i : M →* B} {π : B →* Q} {j : B →* A} {k : Q →* U} {f : A →* U}
  {D : Set (A × ℕ)} {E : Set (U × ℕ)} {S : FiberSequence j k i π f} {a : A}

def GeneratesOver (j : B →* A) (a : A) : Prop :=
  ∀ H : Subgroup A, IsClosed (H : Set A) → j.range ≤ H → a ∈ H → ∀ x, x ∈ H

theorem generates_over {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] {φ : P ≃ₜ* P} (T : ArithmeticAction φ) :
    GeneratesOver (B := ProfiniteGrp.of P) (A := ProfiniteGrp.of T.Total) T.embed T.lift := by
  intro H cl geo fr x
  have m (z) : T.sectionMap z ∈ H := by
    apply proInt_induction (C := fun y => T.sectionMap y ∈ H) (cl.preimage T.continuous_section)
      _ _ _ fr z
    · rw [map_one]
      exact H.one_mem
    · intro a b ha hb
      rw [map_mul]
      exact H.mul_mem ha hb
    intro a ha
    rw [map_inv]
    exact H.inv_mem ha
  have e : T.embed (T.left x) * T.sectionMap (T.right x) = x :=
    SemidirectProduct.inl_left_mul_inr_right _
  exact e ▸ H.mul_mem (geo (show T.embed (T.left x) ∈ T.embed.range from ⟨_,rfl⟩)) (m _)

theorem GeneratesOver.project (h : GeneratesOver j a) (S : FiberSequence j k i π f) :
    GeneratesOver k (f a) := by
  intro H cl geo fr u
  obtain ⟨x,rfl⟩ := S.onto u
  refine h (H.comap f) (cl.preimage S.cont) ?_ fr x
  rintro _ ⟨b,rfl⟩
  exact geo ⟨π b,(S.commute b).symm⟩

def FrobeniusImages (D : Set (A × ℕ)) : Set A := Prod.fst '' D

theorem AffineCurve.Points.closure_map {C : AffineCurve j p} (h : C.Points D) (x : GK C.K) :
    C.map x ∈ closure (FrobeniusImages D) := by
  have d : Dense {g : GK C.K | C.map g ∈ FrobeniusImages D} := by
    apply dense_setOf_of_forall_frobAt C.global (C.cut : Set _) C.cut.finite_toSet
    intro v hv s hs g hg
    exact ⟨_,h v hv s hs g hg,rfl⟩
  apply closure_mono (s := C.map '' {g | C.map g ∈ FrobeniusImages D}) _
    (image_closure_subset_closure_image C.cont ⟨x,d x,rfl⟩)
  rintro _ ⟨g,m,rfl⟩
  exact m

theorem Horizontal.dense {u : U} (gen : GeneratesOver k u) (h : Horizontal k E p u) :
    Dense (FrobeniusImages E) := by
  obtain ⟨Y,H,r,g,C,F,b,_,c,eq,e,m⟩ := h
  let σ := g.comp C.map
  have : CompactSpace (GK C.K) := absoluteGaloisCompact_holds C.K
  have geo : k.range ≤ σ.range := by
    rw [← eq]
    rintro _ ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := C.onto y
    exact ⟨z.val,congrArg g (C.lift z).symm⟩
  have fr : u ∈ σ.range := e.symm ▸ σ.range.mul_mem (geo ⟨b,rfl⟩) ⟨F.lift,rfl⟩
  intro x
  obtain ⟨w,rfl⟩ := gen σ.range (isCompact_range (c.comp C.cont)).isClosed geo fr x
  refine closure_mono ?_ (image_closure_subset_closure_image c ⟨_,m.closure_map w,rfl⟩)
  rintro _ ⟨_,⟨⟨a,d⟩,h,rfl⟩,rfl⟩
  exact ⟨(g a,d),h,rfl⟩

theorem VerticalFamily.closure_fibers (h : VerticalFamily S D E p q) {x : A}
    (d : f x ∈ closure (FrobeniusImages E)) : x ∈ closure (FrobeniusImages D) := by
  have o : IsOpenMap f := f.isOpenMap_of_sigmaCompact S.onto S.cont
  have full : f ⁻¹' (FrobeniusImages E) ⊆ closure (FrobeniusImages D) := by
    intro x hx
    obtain ⟨⟨u,d⟩,m,e⟩ := hx
    change u = f x at e
    obtain ⟨C,F,_,eq,t⟩ := h.curve u d m
    obtain ⟨b,hb⟩ := S.kernel (x*(C.map F.lift)⁻¹) (by rw [map_mul,map_inv,eq,e,mul_inv_cancel])
    obtain ⟨z,rfl⟩ := C.onto b
    have k : C.map z.val = x*(C.map F.lift)⁻¹ := (C.lift z).symm.trans hb
    have w := t.closure_map (z.val * F.lift)
    rw [map_mul,k,inv_mul_cancel_right] at w
    refine closure_mono ?_ w
    rintro _ ⟨⟨y,n⟩,l,rfl⟩
    exact ⟨(y,d*n),l,rfl⟩
  apply closure_minimal full isClosed_closure
  rw [← o.preimage_closure_eq_closure_preimage S.cont]
  exact d

theorem VerticalFamily.dense (h : VerticalFamily S D E p q) (d : Dense (FrobeniusImages E)) :
    Dense (FrobeniusImages D) := by
  exact fun _ => h.closure_fibers (d _)

open Filter in
theorem GeneratesOver.dense_powers [Subsingleton B] (h : GeneratesOver j a)
    (m : ∀ n : ℕ, 0 < n → (a^n,n) ∈ D) : Dense (FrobeniusImages D) := by
  let H := (Subgroup.zpowers a).topologicalClosure
  have geo : j.range ≤ H := by
    rintro _ ⟨b,rfl⟩
    rw [Subsingleton.elim b 1,map_one]
    exact H.one_mem
  intro x
  have e := h H isClosed_closure geo
    ((Subgroup.zpowers a).le_topologicalClosure (Subgroup.mem_zpowers _)) x
  rw [mem_closure_iff_clusterPt]
  refine ClusterPt.mono (mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers.mpr e)
    (le_principal_iff.mpr ?_)
  exact Filter.mem_map.mpr ((eventually_gt_atTop (0 : ℕ)).mono
    fun n hn => ⟨(a^n,n),m n hn,rfl⟩)

/-- The closure includes the whole geometric coset over each
positive power. This also works inside a larger arithmetic group. -/
theorem CohomologyTower.closure_cosets (h : CohomologyTower p q j D a) :
    ∀ y : B, ∀ n : ℕ, 0 < n → j y * a^n ∈ closure (FrobeniusImages D) := by
  induction h with
  | @point B A _ j D a m =>
    intro y n hn
    rw [Subsingleton.elim y 1,map_one,one_mul]
    exact subset_closure ⟨(a^n,n),m n hn,rfl⟩
  | @curve B A j D C F b tests =>
    intro y n _
    have sub : j.range ≤ C.map.range := by
      rintro _ ⟨z,rfl⟩
      obtain ⟨g,rfl⟩ := C.onto z
      exact ⟨g.val,(C.lift g).symm⟩
    obtain ⟨x,hx⟩ := C.map.range.mul_mem (sub ⟨y,rfl⟩)
      (C.map.range.pow_mem (C.map.range.mul_mem (sub ⟨b,rfl⟩) ⟨F.lift,rfl⟩) n)
    rw [← hx]
    exact tests.closure_map x
  | step S v _ ih =>
    intro y n hn
    apply v.closure_fibers
    rw [map_mul,map_pow,S.commute]
    exact ih _ _ hn
  | @shrink B Q A U j k s t L E D a F _ _ pts _ ih =>
    intro y n hn
    obtain ⟨x,rfl⟩ := F.surj y
    have eq : t (j x * a^n) = k (s x) * (t a)^n := by rw [map_mul,map_pow,F.commute]
    refine closure_mono ?_ (image_closure_subset_closure_image F.arith ⟨_,ih x n hn,eq⟩)
    rintro _ ⟨_,⟨⟨g,d⟩,m,rfl⟩,rfl⟩
    exact ⟨(t g,d),pts g d m,rfl⟩

open Filter in
theorem CohomologyTower.dense (h : CohomologyTower p q j D a) (gen : GeneratesOver j a)
    (norm : NormalInclusion j) : Dense (FrobeniusImages D) := by
  let := norm.normal
  let π := QuotientGroup.mk' j.range
  let P := {y : A ⧸ j.range | ∃ n : ℕ, 0 < n ∧ π a ^ n = y}
  have cont : Continuous π := QuotientGroup.continuous_mk
  have op : IsOpenMap π := QuotientGroup.isOpenMap_coe
  let H := (Subgroup.zpowers (π a)).topologicalClosure
  have geo : j.range ≤ H.comap π := by
    intro b m
    change π b ∈ H
    have e : π b = 1 := (QuotientGroup.eq_one_iff _).mpr m
    rw [e]
    exact H.one_mem
  have full : π ⁻¹' P ⊆ closure (FrobeniusImages D) := by
    rintro x ⟨n,hn,e⟩
    rw [← map_pow] at e
    obtain ⟨b,hb⟩ := QuotientGroup.eq_iff_div_mem.mp e.symm
    have w := h.closure_cosets b n hn
    rwa [hb,div_mul_cancel] at w
  intro x
  apply closure_minimal full isClosed_closure
  rw [← op.preimage_closure_eq_closure_preimage cont,mem_preimage,mem_closure_iff_clusterPt]
  have eq : π x ∈ H := gen (H.comap π) (isClosed_closure.preimage cont) geo
    ((Subgroup.zpowers (π a)).le_topologicalClosure (Subgroup.mem_zpowers _)) x
  refine ClusterPt.mono (mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers.mpr eq)
    (le_principal_iff.mpr ?_)
  exact Filter.mem_map.mpr ((eventually_gt_atTop (0 : ℕ)).mono fun n hn => ⟨n,hn,rfl⟩)

end CatLib.Frobenius.Gln
