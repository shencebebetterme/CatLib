/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:05:59 +08:00
-/
import integrations.gln.PunctureLifts

/-! # Towers with tangential sections

Forgetting the last point need not have a section of open curves.
A section of arithmetic groups suffices if the induced point of each
fiber is a Frobenius lift, possibly over a puncture. We only bound
inertia after mapping to the group carrying the source system.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands Module Set Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open scoped Classical

variable {p ℓ : ℕ} {P : ProfiniteGrp.{0}} {D : Set P}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

inductive TangentialTower {J : Type} [Group J] (p ℓ : ℕ) :
    {P : ProfiniteGrp.{0}} → (P →* J) → Set P → Prop where
  | ordinary {P : ProfiniteGrp} {j : P →* J} {D : Set P}
      (tower : CurveTower (A := P) p ℓ D) : TangentialTower p ℓ j D
  | quotient {P Q : ProfiniteGrp.{0}} {j : Q →* J} {D : Set P}
      (f : P →* Q) (c : Continuous f) (onto : Function.Surjective f)
      (tower : TangentialTower p ℓ j (f '' D)) : TangentialTower p ℓ (j.comp f) D
  | cover {P Q : ProfiniteGrp.{0}} {j : P →* J} {D : Set P}
      (f : Q →* P) (c : Continuous f) (o : IsOpenMap f)
      (tower : TangentialTower p ℓ (j.comp f) (f ⁻¹' D)) : TangentialTower p ℓ j D
  | step {P Q F : ProfiniteGrp.{0}} {Γ : Type} [Group Γ] [Group.FG Γ]
      {D : Set P} {T : Set Q} {j : P →* J}
      (s : Γ →* F) (d : DenseRange s)
      (π : P →* Q) (c : Continuous π) (tests : π '' D = T)
      (σ : Q →* P) (cs : Continuous σ)
      (coord : P → F) (at_one : Tendsto coord (𝓝 1) (𝓝 1))
      (fibers : ∀ x ∈ D, ∃ (L : ProfiniteGrp) (U : Set L)
        (C : Presentation (P := L) U p ℓ) (m : L →* P)
        (i : F →ₜ* L) (t : L), Continuous m ∧ MapsTo m U D ∧ C.bounded (j.comp m) ∧
          t ∈ C.allTests ∧ i (coord x)*t ∈ C.allTests ∧
          m t = σ (π x) ∧ m (i (coord x)*t) = x)
      (base : TangentialTower p ℓ (j.comp σ) T) : TangentialTower p ℓ j D

theorem TangentialTower.post {J K : Type} [Group J] [Group K] {j : P →* J}
    (tower : TangentialTower p ℓ j D) (g : J →* K) :
    TangentialTower p ℓ (g.comp j) D := by
  induction tower with
  | ordinary T => exact .ordinary T
  | quotient f c o _ ih => exact .quotient f c o ih
  | cover f c o _ ih => exact .cover f c o ih
  | step s d π c tests σ cs coord one fibers _ ih =>
    refine .step s d π c tests σ cs coord one ?_ ih
    intro x hx
    obtain ⟨L,U,C,m,i,t,cm,mt,⟨r,pos,kill⟩,a,b⟩ := fibers x hx
    refine ⟨L,U,C,m,i,t,cm,mt,⟨r,pos,?_⟩,a,b⟩
    intro v z hz
    exact (congrArg g (kill v z hz)).trans (map_one g)

variable {G B : Type} [Group G] [Group.FG G] [Group B] [TopologicalSpace B]
  {φ : B ≃ₜ* B} {A : ArithmeticAction φ} {s : G →* B}
  [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {ρ : Representation ℂ A.Total V} {j : P →* A.Total} {S : Set (PadicAlgCl ℓ)}

theorem TangentialTower.near_of_bounded (tower : TangentialTower p ℓ j D)
    (th : CurveTheorems) (dense : DenseRange s) (c : PlaceContinuous κ.toRingHom ρ)
    (cl : IsClosed S) (b : TotallyBounded S) (cj : Continuous j)
    (a : ∀ x ∈ D, Controlled ι.toRingHom S (pull ρ j) x) :
    NearIdentity ι.toRingHom D (pull ρ j) := by
  induction tower with
  | ordinary tower =>
    have l := tower.lifts th dense c _ cj (fun _ h => (a _ h).unit) (fun _ h => (a _ h).pure)
    exact l.near_of_bounded b (fun _ h => (a _ h).trace)
  | @quotient P Q j D f cf onto _ ih =>
    have h := ih ((cf.isClosedMap.isQuotientMap cf onto).continuous_iff.mpr cj) (by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨(a _ hx).unit,(a _ hx).pure,(a _ hx).trace⟩)
    apply NearIdentity.of_eventually
    intro ε pos
    have tend : Tendsto f (𝓝 1) (𝓝 1) := by simpa using cf.tendsto 1
    filter_upwards [tend.eventually (h.eventually pos)] with x hx hd
    have m := hx (mem_image_of_mem _ hd)
    change dist (ι.toRingHom (character (pull ρ j) (f x)))
      (ι.toRingHom (character (pull ρ j) (f 1))) ≤ ε
    rwa [map_one f]
  | cover f cf o _ ih =>
    exact NearIdentity.of_open f o (ih (cj.comp cf) fun x hx => (a _ hx).pullback)
  | @step P Q F Γ _ _ D T j s d π cp tests σ cs coord one fibers _ ih =>
    have data (x) (hx : x ∈ D) :
        Controlled ι.toRingHom S (pull ρ j) (σ (π x)) ∧
        ∃ (L : ProfiniteGrp.{0}) (τ : Representation ℂ L V) (i : F →ₜ* L) (t : L),
          PlaceContinuous ι.toRingHom τ ∧ (∀ z, ι (character τ z) ∈ S) ∧
          character τ t = character (pull ρ j) (σ (π x)) ∧
          character τ (i (coord x)*t) = character (pull ρ j) x := by
      obtain ⟨L,U,C,m,i,t,cm,mt,⟨r,pos,kill⟩,ht,hi,eq,e⟩ := fibers x hx
      have k (v) (g) (hg : g ∈ (places C.field.k C.field.K).inertia v) :
          pull (pull ρ j) m (C.field.map (g^r)) = 1 := by
        change ρ ((j.comp m) _) = 1
        rw [kill v g hg,map_one ρ]
      obtain ⟨τ,ct,mem,res⟩ := C.at_punctures th (ρ := pull (pull ρ j) m)
        (c.comp (cj.comp cm)) cl (fun z hz => (a _ (mt hz)).pullback) pos k
      refine ⟨?_,L,τ,i,t,ct,mem,?_,?_⟩
      · rw [← eq]
        exact ⟨(res t ht).2.unit,(res t ht).2.pure,(res t ht).2.trace⟩
      · rw [← eq]
        exact (res t ht).1
      exact (res _ hi).1.trans (congrArg (character (pull ρ j)) e)
    apply NearIdentity.of_tangent d π cp (fun x hx => tests ▸ mem_image_of_mem _ hx) σ _
      coord one b (fun x hx => (data x hx).2)
    apply ih (cj.comp cs)
    rw [← tests]
    rintro _ ⟨x,hx,rfl⟩
    exact (data x hx).1.pullback

theorem TangentialTower.near (tower : TangentialTower p ℓ j D) (th : CurveTheorems)
    (dense : DenseRange s) (c : PlaceContinuous κ.toRingHom ρ) (cj : Continuous j)
    (u : ∀ x ∈ D, UnitsAt ι.toRingHom (pull ρ j) x)
    (pur : ∀ x ∈ D, PureAt (pull ρ j) x)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (field : ∀ x ∈ D, character (pull ρ j) x ∈ E) : NearIdentity ι.toRingHom D (pull ρ j) := by
  obtain ⟨S,cl,b,a⟩ := Controlled.exists_of_field ι u pur E field
  exact tower.near_of_bounded th dense c cl b cj a

open Lean in
run_cmd do
  for name in [``TangentialTower.post, ``TangentialTower.near] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
