/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:52:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteLabels
public import CatLib.FusionCategory.Frobenius.PowerCover

/-! # The arithmetic inclusion of a finite cover

Identify the entire arithmetic group of the cover with the open
kernel of the labels. In particular the arithmetic section and all
marked loops have their prescribed images under the inclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {G H F : Type} [Group G] [Group H] [Group F]
  {S : Set G} {T : Set H} {i : H →* G} {f : G →* F} {r p e : ℕ}
  {M : MarkedFrobenius S r p} {N : MarkedFrobenius T r p}
  {U : M.QuotientAction e} {V : N.QuotientAction e}

theorem MarkedFrobenius.dense (U : M.QuotientAction e) :
    DenseRange fun x : G × ProInt => U.embed (markPower S r p x.1) * U.sectionMap x.2 := by
  have d := U.coords.symm.surjective.denseRange.comp
    ((markPower_dense S r p).prodMap (denseRange_id (X := ProInt))) U.coords.symm.continuous
  convert d using 1
  funext x
  exact (SemidirectProduct.mk_eq_inl_mul_inr x.2 (markPower S r p x.1)).symm

/-- The open cover respects the section and all the markings. -/
structure ArithmeticCover (i : H →* G) (R : MarkedFrobenius.Labels U f)
    (V : N.QuotientAction e) where
  map : V.Total →* U.Total
  cont : Continuous map
  inj : Function.Injective map
  image : map.range = R.action.ker
  marked : ∀ h, map (V.embed (markPower T r p h)) = U.embed (markPower S r p (i h))
  section_eq : ∀ z, map (V.sectionMap z) = U.sectionMap z

namespace ArithmeticCover

variable {R : MarkedFrobenius.Labels U f} (C : ArithmeticCover i R V)

theorem isOpenMap : IsOpenMap C.map := by
  apply (C.cont.isClosedEmbedding C.inj).isInducing.isOpenMap
  change IsOpen (C.map.range : Set U.Total)
  rw [C.image]
  exact R.openKernel

theorem lift : C.map V.lift = U.lift := C.section_eq _

theorem exists_of_inclusion (h : MarkedCover i f T S)
    (R : MarkedFrobenius.Labels U f) (V : N.QuotientAction e)
    {j : primePowerGroup T r p →* primePowerGroup S r p}
    (c : Continuous j) (a : Function.Injective j)
    (on_mark : ∀ g, j (markPower T r p g) = markPower S r p (i g))
    (comm : ∀ x, j (N.quotientAction x) = M.quotientAction (j x)) :
    Nonempty (ArithmeticCover i R V) := by
  have act := commute_power comm e
  let m := V.induced U c act
  have ct : Continuous m := V.induced_continuous U c act
  have inj : Function.Injective m := by
    intro x y eq
    apply V.coords.injective
    exact Prod.ext (a (congrArg U.left eq)) (congrArg U.right eq)
  have sec (z) : m (V.sectionMap z) = U.sectionMap z := SemidirectProduct.map_inr _ _ _ _
  have lab (x) : m (V.embed (markPower T r p x)) = U.embed (markPower S r p (i x)) := by
    rw [← on_mark]
    exact SemidirectProduct.map_inl _ _ _ _
  refine ⟨⟨m,ct,inj,?_,lab,sec⟩⟩
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    have cl : IsClosed (R.action.ker : Set U.Total) :=
      (show OpenSubgroup U.Total from ⟨R.action.ker,R.openKernel⟩).isClosed
    refine (MarkedFrobenius.dense V).induction_on y (cl.preimage ct) ?_
    rintro ⟨x,z⟩
    change R.action (m (V.embed (markPower T r p x) * V.sectionMap z)) = 1
    rw [map_mul,lab,sec,map_mul,R.braid,R.section_eq,mul_one]
    change i x ∈ f.ker
    rw [← h.image]
    exact ⟨x,rfl⟩
  intro x hx
  have sub (a : R.ordered) : R.includeOrdered a ∈ m.range := by
    refine R.dense.induction_on a ((isCompact_range ct).isClosed.preimage R.continuous) ?_
    rintro ⟨⟨g,hg⟩,z⟩
    rw [← h.image] at hg
    obtain ⟨x,rfl⟩ := hg
    refine ⟨V.embed (markPower T r p x) * V.sectionMap z,?_⟩
    rw [map_mul,lab,sec]
    rfl
  exact sub (show R.action.ker from ⟨x,hx⟩)

/-- The inclusion is determined by the marked discrete group and
the arithmetic section, independently of the labels used to present it. -/
theorem map_unique {R' : MarkedFrobenius.Labels U f} (C' : ArithmeticCover i R' V) :
    C.map = C'.map := by
  ext x
  refine (MarkedFrobenius.dense V).induction_on x (isClosed_eq C.cont C'.cont) ?_
  rintro ⟨h,z⟩
  change C.map (V.embed (markPower T r p h) * V.sectionMap z) =
    C'.map (V.embed (markPower T r p h) * V.sectionMap z)
  rw [map_mul,map_mul,C.marked,C'.marked,C.section_eq,C'.section_eq]

end ArithmeticCover
end CatLib.Frobenius.External.Companion
