/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:05:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProfiniteImages
public import CatLib.FusionCategory.Frobenius.PrimaryLift

/-! # Recovering a marked map from existence of finite quotients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Images

open Topology
variable {P B Q D G : Type} [Group P] [Group B] [Group Q] [Group D] [Group G]
  [TopologicalSpace P] [TopologicalSpace B] {p : ℕ}

/-- It suffices to solve each finite lifting problem without specifying
the map to the base quotient. -/
def Gives (p : ℕ) (B : Type) [Group B] [TopologicalSpace B] (a : P →* Q) : Prop :=
  ∀ (D : Type) [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (f : P →* D), Continuous f → Surjective f →
      (∀ x ∈ a.ker, Primary p x → f x = 1) →
      ∃ g : B →* D, Continuous g ∧ Surjective g

theorem Gives.weaken {R : Type} [Group R] {a : P →* Q} {b : P →* R}
    (h : Gives p B a) (le : a.ker ≤ b.ker) : Gives p B b :=
  fun D _ _ _ _ f c s k => h D f c s fun x m => k x (le m)

theorem finite_maps [Group.FG G] [Finite D] [TopologicalSpace D] [T2Space D]
    {u : G →* B} (d : DenseRange u) : Finite (B →ₜ* D) := by
  have : Finite (G →* D) := hom_finite _ _
  apply Finite.of_injective (fun g : B →ₜ* D => g.toMonoidHom.comp u)
  intro f g e
  exact ContinuousMonoidHom.ext fun x => congrFun
    (d.equalizer f.continuous g.continuous (funext fun y => DFunLike.congr_fun e y)) x

variable [TopologicalSpace D] [Finite D] [DiscreteTopology D]

/-- Adjoining one coordinate to the tuple of all continuous maps B → D
cannot enlarge the image if the enlarged group is a quotient of B. -/
theorem Gives.factor [Group.FG G] {u : G →* B} (d : DenseRange u)
    (s : P →* B) (c : Continuous s) (e : Surjective s)
    {a : P →* Q} (h : Gives p B a) (f : P →* D) (cf : Continuous f)
    (k : ∀ x ∈ a.ker, Primary p x →
      f x = 1 ∧ ∀ g : B →ₜ* D, g (s x) = 1) :
    ∃ g : B →ₜ* D, ∀ x, g (s x) = f x := by
  have : Finite (B →ₜ* D) := finite_maps d
  let I := Option (B →ₜ* D)
  let t : I → P →* D := fun i => i.elim f (fun g => g.toMonoidHom.comp s)
  let F : P →* (I → D) := MonoidHom.pi t
  have cont : Continuous F := by
    apply continuous_pi
    rintro (_|g)
    · exact cf
    exact g.continuous.comp c
  obtain ⟨v,cv,sv⟩ := h F.range F.rangeRestrict (cont.subtype_mk _) F.rangeRestrict_surjective
    (fun x m hx => Subtype.ext (funext fun i => by
      cases i with
      | none => exact (k x m hx).1
      | some g => exact (k x m hx).2 g))
  let proj (i : I) : B →ₜ* D := {
    toFun := fun b => (v b).val i
    map_mul' := fun x y => by rw [map_mul]; rfl
    map_one' := by rw [map_one]; rfl
    continuous_toFun := (continuous_apply i).comp (continuous_subtype_val.comp cv) }
  have sep {i j} (eq : proj i = proj j) (x : P) : t i x = t j x := by
    obtain ⟨b,hb⟩ := sv (F.rangeRestrict x)
    change (F.rangeRestrict x).val i = (F.rangeRestrict x).val j
    rw [← hb]
    exact DFunLike.congr_fun eq b
  have inj : Injective fun g : B →ₜ* D => proj (some g) := by
    intro g l eq
    apply ContinuousMonoidHom.ext
    intro b
    obtain ⟨x,rfl⟩ := e b
    exact sep eq x
  obtain ⟨g,hg⟩ := Finite.surjective_of_injective inj (proj none)
  exact ⟨g,sep hg⟩

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]
    [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B]

theorem onCovers [Group.FG G] {u : G →* P} (d : DenseRange u) (hp : p.Prime)
    (s : P →* B) (c : Continuous s) (e : Surjective s)
    (lift : ∀ N : OpenNormalSubgroup B, Gives p B ((project N).comp s)) :
    OnCovers p s := by
  intro U op le A _ card f o
  let L := f.ker.map U.subtype
  have ol : IsOpen (L : Set P) := op.isOpenMap_subtype_val _ o
  obtain ⟨M,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ol L.one_mem
  have inc : M.toSubgroup ≤ L.normalCore := fun x m b =>
    sub ((inferInstance : M.toSubgroup.Normal).conj_mem x m b)
  let W : OpenNormalSubgroup P := ⟨⟨L.normalCore,Subgroup.isOpen_mono inc M.isOpen⟩,inferInstance⟩
  have dense : DenseRange (s.comp u) := e.denseRange.comp d c
  have : DiscreteTopology (Part W) := QuotientGroup.discreteTopology W.isOpen
  have : Finite (Part W) := finite_of_compact_of_discrete
  have : Finite (B →ₜ* Part W) := finite_maps dense
  let V := (s '' (U : Set P)ᶜ)ᶜ ∩ ⋂ g : B →ₜ* Part W, {b | g b = 1}
  have v : IsOpen V := by
    apply IsOpen.inter (c.isClosedMap _ op.isClosed_compl).isOpen_compl
    exact isOpen_iInter_of_finite fun g => (isOpen_discrete {(1 : Part W)}).preimage g.continuous
  obtain ⟨N,hn⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one v
    ⟨by rintro ⟨x,hx,t⟩; exact hx (le t),mem_iInter.mpr fun g => map_one _⟩
  have inside (x : P) (hx : s x ∈ N) : x ∈ U := not_not.mp fun t => (hn hx).1 ⟨x,t,rfl⟩
  have kill (x : P) (m : x ∈ ((project N).comp s).ker) (a : Primary p x) :
      project W x = 1 ∧ ∀ g : B →ₜ* Part W, g (s x) = 1 := by
    have n : s x ∈ N := (QuotientGroup.eq_one_iff _).mp m
    refine ⟨(QuotientGroup.eq_one_iff _).mpr ?_,fun g => (mem_iInter.mp (hn n).2 g : s x ∈ {b | g b = 1})⟩
    intro b
    have u' := inside (b*x*b⁻¹) ((inferInstance : ((project N).comp s).ker.Normal).conj_mem
      x m b |> (QuotientGroup.eq_one_iff (s (b*x*b⁻¹))).mp)
    exact ⟨⟨_,u'⟩,Primary.trivial hp f o card
      (Primary.subgroup (x := ⟨_,u'⟩) (a.conjugate b)),rfl⟩
  obtain ⟨g,hg⟩ := (lift N).factor dense s c e (project W) QuotientGroup.continuous_mk kill
  intro x hx
  have hw : x.val ∈ W.toSubgroup := (QuotientGroup.eq_one_iff _).mp (by
    change project W x.val = 1
    rw [← hg,show s x.val = 1 from hx,map_one])
  obtain ⟨y,hy,ey⟩ := L.normalCore_le hw
  exact Subtype.ext ey ▸ hy

end Images

end CatLib.Frobenius.External.Companion.Specialization
