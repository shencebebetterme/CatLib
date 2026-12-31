/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:16:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ViewedBraids

/-! # Connected complex covers over the lifted configuration layer -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)

theorem semilocally (H : Subgroup (Equiv.Perm (Fin n))) [Nonempty (Space n)] :
    SemilocallySimplyConnected (Colored H) := by
  let a := (isOpen_shape n).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let _ : ChartedSpace (Fin n → ℂ) (Space n) := {
    atlas := {a}
    chartAt := fun _ => a
    mem_chart_source := fun _ => mem_univ _
    chart_mem_atlas := fun _ => rfl }
  have _ : ChartedSpace (Fin n → ℂ) (Colored H) := (marking H).loc.chartedSpace (marking H).onto
  exact ChartedSpace.semilocallySimplyConnected (Fin n → ℂ) _

include A in
theorem Labels.finite : Finite J := by
  choose g hg using A.all
  let u : H × P.layer.group → J := fun x =>
    g x.1 * (⟨x.2.val,A.contains x.2.2⟩ : J)
  have : Finite P.layer.group := P.layer.finite
  apply Finite.of_surjective u
  intro b
  obtain ⟨s,e⟩ := A.acts b
  have f : ((g s)⁻¹ * b).val ∈ P.layer.group := A.fixed _ fun i => by
    change (g s).val.symm (b.val _) = _
    rw [e,← hg,RingEquiv.symm_apply_apply]
  exact ⟨(s,⟨_,f⟩),mul_inv_cancel_left _ _⟩

theorem locally (H : Subgroup (Equiv.Perm (Fin n))) :
    LocallyPathConnectedSpace (Colored H) :=
  ((marking H).loc.isOpenMap.isQuotientMap (forget H).continuous (marking H).onto).locallyPathConnectedSpace

variable {ι : Type*} {D Q : Type} [Group D] [Group Q] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {V : ValuationSubring ℂ}
    (lab : Labels P (colorPerm w) J) (pos : 0 < m)

theorem Labels.covering (lab : Labels P (colorPerm w) J) (pos : 0 < m) :
    let _ := scalarTower P.params P.layer.le
    let _ := lab.scalar.action
    IsQuotientCoveringMap (forget (colorPerm w) ∘ P.project) J :=
  lab.regular (marking _) pos

/-- A connected cover of the lifted configuration, of degree prime to p
over the specified finite layer. The order condition records the target
quotient along every complex loop. -/
structure Refinement (p : ℕ) (lab : Labels P (colorPerm w) J) (pos : 0 < m)
    (f : stabilizer w →* D) where
  Z : Type
  U : Type
  [top : TopologicalSpace Z]
  [paths : PathConnectedSpace Z]
  [grp : Group U]
  [finite : Finite U]
  [action : MulAction U Z]
  r : Z → Colored (colorPerm w)
  cover : IsQuotientCoveringMap r U
  a : U →* J
  d : U →* D
  proj : let _ := scalarTower P.params P.layer.le; C(Z,Point B S')
  joint : let _ := scalarTower P.params P.layer.le
          let _ := lab.scalar.action
          Joint p (lab.covering pos) (viewed f) cover a d proj

attribute [instance] Refinement.top Refinement.paths Refinement.grp Refinement.finite Refinement.action

theorem Labels.refine [Finite D] (hn : 0 < n)
    (good : Good V (origin n).val) (π : J →* Q) (f : stabilizer w →* D)
    (s : Surjective f) :
    let _ := scalarTower P.params P.layer.le
    let _ := lab.scalar.action
    let T := record (lab.covering pos) π
    Bounds V (colorPerm w) m T →
    (¬p ∣ Nat.card ((braidImage hn T).ker.map f)) →
    Nonempty (Refinement p lab pos f) := by
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  let C := lab.covering pos
  have := P.paths
  have := lab.finite
  have := locally (colorPerm w)
  have : Nonempty (Space n) := ⟨P.project (Classical.arbitrary _)⟩
  have := C.surjective.pathConnectedSpace C.continuous
  intro _ _ _ t e
  have k := relative_view hn f C π t good
  obtain ⟨Z,U,_,_,_,_,_,r,W,a,d,F,h⟩ :=
    joint C (pick C (start hn w)) (viewed f) (semilocally (colorPerm w)) (view_surj hn f s)
      (fun h => e (h.trans (Subgroup.card_dvd_of_le k)))
  exact ⟨⟨Z,U,r,W,a,d,F,h⟩⟩

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
