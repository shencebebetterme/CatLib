/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:34:39 +08:00
-/
import integrations.gln.InertiaDescent
import integrations.gln.Geometry
import integrations.gln.TangentialTower

/-! # Constructing the companion before imposing meridian powers

One may carry out the finite-quotient tests and the congruence argument
on a larger open group. The resulting representation descends to the
group used in the comparison of rigidity.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {G H U B V : Type} [Group G] [Group H] [Group U] [Group B]
  [TopologicalSpace B] [TopologicalSpace U] {φ : B ≃ₜ* B}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}

omit [Fact p.Prime] [Fact ℓ.Prime] [TopologicalSpace U] in
/-- Keep multiplicities when projecting point classes to the quotient. -/
def projectPoints (Z : FrobeniusPoints H) (j : H →* U) : FrobeniusPoints U where
  forward := j '' Z.forward
  powers := by
    rintro _ ⟨x,hx,rfl⟩ n hn
    exact ⟨x^n,Z.powers x hx n hn,map_pow j x n⟩
  points n := (Z.points n).map j
  mem := by
    intro n hn y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    exact ⟨x,Z.mem n hn x hx,rfl⟩
  high := Z.high
  middle := Z.middle
  pos := Z.pos
  gap := Z.gap

/-- The point lists and tower used for the companion may live over
a group mapping onto the one used for rigidity. -/
def OpenConstruction (D : Set U) (p ℓ : ℕ) [Fact p.Prime] : Prop :=
  ∃ (P : ProfiniteGrp) (j : P →* U) (Z : FrobeniusPoints P),
    Continuous j ∧ Function.Surjective j ∧ j '' Z.forward = D ∧
    Listed Z ∧ FiniteSlicing Z p ℓ j ∧ TangentialTower (P := P) p ℓ j Z.forward ∧
    GeneratedByInertia j Z.forward p ℓ

omit [Fact ℓ.Prime] in
theorem OpenConstruction.direct [CompactSpace U] [IsTopologicalGroup U]
    [TotallyDisconnectedSpace U] {X : FrobeniusPoints U} (l : Listed X)
    (h : FiniteSlicing X p ℓ (MonoidHom.id U))
    (t : CurveTower (A := ProfiniteGrp.of U) p ℓ X.forward) :
    OpenConstruction X.forward p ℓ :=
  ⟨ProfiniteGrp.of U,MonoidHom.id U,X,continuous_id,Function.surjective_id,
    Set.image_id _,l,h,.ordinary t,GeneratedByInertia.id _ _ _⟩

variable [Group.FG G] {s : G →* B} {A : ArithmeticAction φ} {X : FrobeniusPoints A.Total}
  [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]

theorem OpenConstruction.realized (h : OpenConstruction X.forward p ℓ) (d : DenseRange s)
    (rig : CarriesRigidity V A.embed X.forward κ ι) : RealizedTests V κ ι A X := by
  obtain ⟨P,j,Z,cj,sj,im,l,test,tower,k⟩ := h
  have de : Dense X.forward := im ▸ sj.denseRange.dense_image cj (test.dense l)
  refine ⟨de,?_,rig⟩
  intro π c ir det
  have u := c.comp cj
  have a := irreducible_pull_dense c sj.denseRange ir
  have b := det.pull j
  have v := test.values l ι u a b
  have pur : ∀ x ∈ Z.forward, PureAt (pull π j) x := fun x hx => (v x hx).1.pureAt
  obtain ⟨E,_,tr⟩ := test.trace_field l ι u a b
  obtain ⟨τ,ct,it,_,poly⟩ := test.glue l u a b (tower.near curveTheorems d c cj
    (ι := ι) (fun x hx => (v x hx).2) pur E tr)
  obtain ⟨σ,cs,eq⟩ := k.factor cj sj u ct pur poly
  subst τ
  have agree : ∀ x ∈ X.forward, (π x).charpoly = (σ x).charpoly := by
    rw [← im]
    rintro _ ⟨y,hy,rfl⟩
    exact poly y hy
  refine ⟨?_,σ,cs,irreducible_of_pull j it,finite_det_of_charpoly de cs det agree,agree⟩
  rw [← im]
  rintro _ ⟨y,hy,rfl⟩
  exact pur y hy

open Lean in
run_cmd do
  for name in [``Slice.punctured, ``SeenInertia.trivial, ``GeneratedByInertia.factor,
      ``OpenConstruction.realized] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
