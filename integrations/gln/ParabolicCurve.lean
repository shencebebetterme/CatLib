/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:33:27 +08:00
-/
import integrations.gln.CurveDuality
import CatLib.FusionCategory.Frobenius.QuasiRigid.ParabolicCover

/-! # The middle weight with local coboundaries at every puncture

No bound on inertia is required. Use one rational point outside the
ramification set for the residue calculation on a finite cover.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open FunctionFieldLanglands ProductFormulaTraceTheory
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open HE HR LocalFrobenius GeometricIndexFinite ComapCoprimePartFixed
open Module adicCocycles
variable {ℓ p : ℕ} [Fact ℓ.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  {H : Subgroup (GK K)} {Z : ValuationSubringSet K}
local notation "Γ" => GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K))
local notation "Δ" => GeometricGaloisSubgroup₇ p H
variable [Fact p.Prime] [Finite k] [CharP k p]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ (GK K) V}

theorem galois_lower_local [CompactSpace (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)))]
    (N : NormalInclusion (Γ).subtype) (P : InvariantForm ρ)
    (z : adicCocycles κ.toRingHom (pull ρ (Γ).subtype))
    (hK : B.IsFunField k K) (hp : ℓ ≠ p) (few : Z.Finite)
    {w : ClosureValuationSubring K} (hw : below w ∉ Z) (nt : below w ≠ ⊤)
    {a : GK K} (fr : FrobAt a w)
    (card : Nat.card (IsLocalRing.ResidueField (below w)) = Nat.card k)
    (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    (c : PlaceContinuous κ.toRingHom ρ) (unr : ∀ g ∈ InertiaOff₂ Z, ρ g = 1)
    (pure : ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → PureAt ρ g)
    (all : ∀ g : Γ, ∀ v : ClosureValuationSubring K, v ≠ ⊤ → InertAt g.val v →
      ExactAt z g)
    {l : ℂ} (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) l (mkClass κ.toRingHom (pull ρ (Γ).subtype) z)) :
    middleRadius (Nat.card k) ≤ ‖l‖ := by
  have h : IsFunctionFieldCharPrimeToEll ℓ p k K := ⟨Fact.out,hp,inferInstance,inferInstance,hK⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have geom : InertiaOff₂ Z ⊆ (Γ).subtype.range := by
    rw [Subgroup.range_subtype]
    rintro g ⟨w,hw,m⟩
    exact ge_in h hw.1 m (Subgroup.mem_top _)
  have kills (g : Γ) (m : g.val ∈ InertiaOff₂ Z) : eval g z = 0 := by
    have u : pull ρ (Γ).subtype g = 1 := unr _ m
    obtain ⟨v,hv,mv⟩ := m
    exact (all g v hv.1 mv).zero u
  obtain ⟨J,off,small⟩ := N.small_extension P z one_pos c geom (stable_off h Z)
    (fun g m => ⟨unr _ m,kills _ m⟩)
  let H := J.toSubgroup
  let M := GeometricGaloisSubgroup₇ p H
  let f := QuotientGroup.mk' H
  have ker : f.ker = H := QuotientGroup.ker_mk' _
  let n := Nat.card (GK K ⧸ H)
  have hn : 0 < n := Nat.card_pos
  have ha : f (a^n) = 1 := by rw [map_pow]; exact pow_card_eq_one'
  have : CompactSpace M := geo_compact h (H := H) J.isOpen
  have u := geo_kernel p J.isOpen ker
  have L := geo_normal p H
  have nw : w ≠ ⊤ := fun e => nt (by rw [e]; rfl)
  obtain ⟨T,hT,sub,mw,t,it,res,_⟩ := marked_curve h (H := H) J.isOpen nw few
  have inc : InertiaOff₂ T ⊆ InertiaOff₂ Z := by
    rintro g ⟨v,hv,i⟩
    exact ⟨v,⟨hv.1,fun e => hv.2 (sub e)⟩,i⟩
  have W := cover_weights_off L J.isOpen ker hK hp hT mw nt a pow ha
    (inc.trans off) c (fun g m => unr g (inc m))
    (fun v m => pure v ⟨m.1,fun e => m.2 (sub e)⟩)
    (D := {g | g.val ∈ InertiaOff₂ T}) (fun _ m => m)
  have wt : t.val ∈ InertiaOff₂ Z := ⟨w,⟨nw,hw⟩,it⟩
  refine u.marked_lower N L P z c hp Nat.card_pos hn res (primary_error hK L nw fr card it)
    (other_stable h L fr n) ⟨unr _ wt,kills _ wt⟩ (fun _ m => unr _ (inc m)) ?_ ?_ W ev
  · rintro g ⟨v,nv,_,iv⟩
    exact all (geoInclusion p H g) v nv iv
  intro g
  have m := small (geoInclusion p H g) (ge_le g.property)
  exact ⟨m.1,m.2.1⟩

theorem galois_local_weight [CompactSpace (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)))]
    (N : NormalInclusion (Γ).subtype) (P : InvariantForm ρ)
    (z : adicCocycles κ.toRingHom (pull ρ (Γ).subtype))
    (hK : B.IsFunField k K) (hp : ℓ ≠ p) (few : Z.Finite)
    {w : ClosureValuationSubring K} (hw : below w ∉ Z) (nt : below w ≠ ⊤)
    {a : GK K} (fr : FrobAt a w)
    (card : Nat.card (IsLocalRing.ResidueField (below w)) = Nat.card k)
    (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    (c : PlaceContinuous κ.toRingHom ρ) (unr : ∀ g ∈ InertiaOff₂ Z, ρ g = 1)
    (pure : ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → PureAt ρ g)
    (all : ∀ g : Γ, ∀ v : ClosureValuationSubring K, v ≠ ⊤ → InertAt g.val v →
      ExactAt z g)
    {l : ℂ} (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) l (mkClass κ.toRingHom (pull ρ (Γ).subtype) z)) :
    ‖l‖ = middleRadius (Nat.card k) := by
  refine le_antisymm ?_ (galois_lower_local N P z hK hp few hw nt fr card pow c unr pure all ev)
  let T := insert (below w) Z
  have inc : InertiaOff₂ T ⊆ InertiaOff₂ Z := by
    rintro g ⟨v,hv,i⟩
    exact ⟨v,⟨hv.1,fun e => hv.2 (.inr e)⟩,i⟩
  have W := galois_weights N hK hp (few.insert (below w)) ⟨_,Set.mem_insert _ _,nt⟩ a pow c
    (fun g m => unr g (inc m)) (fun v m => pure v ⟨m.1,fun e => m.2 (.inr e)⟩)
  have kills (g : Γ) (m : g.val ∈ InertiaOff₂ T) : eval g z = 0 := by
    have u : pull ρ (Γ).subtype g = 1 := unr _ (inc m)
    obtain ⟨v,hv,mv⟩ := m
    exact (all g v hv.1 mv).zero u
  have b := W.bound ⟨z,kills,rfl⟩ ev
  simpa only [pow_one] using middleRadius_pow (q := Nat.card k) (d := 1)
    (z := l) Nat.card_pos (by simpa only [pow_one] using b)

open Lean in
run_cmd do
  for name in [``marked_tower, ``marked_curve, ``cover_weights_off,
      ``galois_lower_local, ``galois_local_weight] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
