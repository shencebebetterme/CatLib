/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:33:27 +08:00
-/
import integrations.gln.CurveDuality
import integrations.gln.GaloisCosets
import CatLib.FusionCategory.Frobenius.QuasiRigid.ParabolicCover

/-! # The middle weight with local coboundaries at every puncture

No bound on inertia is required. Use one closed point outside the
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

theorem galois_lower_at [CompactSpace (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)))]
    (N : NormalInclusion (Γ).subtype) (P : InvariantForm ρ)
    (z : adicCocycles κ.toRingHom (pull ρ (Γ).subtype))
    (hK : B.IsFunField k K) (hp : ℓ ≠ p) (few : Z.Finite)
    {w : ClosureValuationSubring K} (hw : below w ∉ Z) (nt : below w ≠ ⊤)
    {b : GK K} (fr : FrobAt b w) {d : ℕ} (hd : 0 < d)
    (card : Nat.card (IsLocalRing.ResidueField (below w)) = Nat.card k ^ d)
    {a : GK K} (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    (eq : ∃ g : Γ, b = g.val * a^d)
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
  have ha : f (b^n) = 1 := by rw [map_pow]; exact pow_card_eq_one'
  have : CompactSpace M := geo_compact h (H := H) J.isOpen
  have u := geo_kernel p J.isOpen ker
  have L := geo_normal p H
  have nw : w ≠ ⊤ := fun e => nt (by rw [e]; rfl)
  obtain ⟨T,hT,sub,mw,t,it,res,_⟩ := marked_curve h (H := H) J.isOpen nw few
  have inc : InertiaOff₂ T ⊆ InertiaOff₂ Z := by
    rintro g ⟨v,hv,i⟩
    exact ⟨v,⟨hv.1,fun e => hv.2 (sub e)⟩,i⟩
  have W := cover_weights_degree L J.isOpen ker hK hp hT mw nt a pow eq ha
    (inc.trans off) c (fun g m => unr g (inc m))
    (fun v m => pure v ⟨m.1,fun e => m.2 (sub e)⟩)
    (D := {g | g.val ∈ InertiaOff₂ T}) (fun _ m => m)
  have wt : t.val ∈ InertiaOff₂ Z := ⟨w,⟨nw,hw⟩,it⟩
  have e : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) b) (l^d) (mkClass κ.toRingHom (pull ρ (Γ).subtype) z) := by
    obtain ⟨g,rfl⟩ := eq
    rw [map_mul,show g.val = (Γ).subtype g from rfl,N.h1_trivial c,one_mul,map_pow]
    exact ⟨End.mem_eigenspace_iff.mpr (ev.pow_apply d),ev.2⟩
  apply (pow_le_pow_iff_left₀ (middleRadius_pos Nat.card_pos).le (norm_nonneg l) hd.ne').mp
  rw [← middleRadius_power,← norm_pow]
  refine u.marked_lower N L P z c hp (pow_pos Nat.card_pos _) hn res
    (primary_error_at hK L nw fr card it) (other_stable h L fr n)
    ⟨unr _ wt,kills _ wt⟩ (fun _ m => unr _ (inc m)) ?_ ?_ W e
  · rintro g ⟨v,nv,_,iv⟩
    exact all (geoInclusion p H g) v nv iv
  intro g
  have m := small (geoInclusion p H g) (ge_le g.property)
  exact ⟨m.1,m.2.1⟩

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
  exact galois_lower_at N P z hK hp few hw nt fr (d := 1) one_pos (by rwa [pow_one])
    pow ⟨1,by simp⟩ c unr pure all ev

theorem galois_weight_at [CompactSpace (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)))]
    (N : NormalInclusion (Γ).subtype) (P : InvariantForm ρ)
    (z : adicCocycles κ.toRingHom (pull ρ (Γ).subtype))
    (hK : B.IsFunField k K) (hp : ℓ ≠ p) (few : Z.Finite)
    {w : ClosureValuationSubring K} (hw : below w ∉ Z) (nt : below w ≠ ⊤)
    {b : GK K} (fr : FrobAt b w) {d : ℕ} (hd : 0 < d)
    (card : Nat.card (IsLocalRing.ResidueField (below w)) = Nat.card k ^ d)
    {a : GK K} (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    (eq : ∃ g : Γ, b = g.val * a^d)
    (c : PlaceContinuous κ.toRingHom ρ) (unr : ∀ g ∈ InertiaOff₂ Z, ρ g = 1)
    (pure : ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → PureAt ρ g)
    (all : ∀ g : Γ, ∀ v : ClosureValuationSubring K, v ≠ ⊤ → InertAt g.val v →
      ExactAt z g)
    {l : ℂ} (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) l (mkClass κ.toRingHom (pull ρ (Γ).subtype) z)) :
    ‖l‖ = middleRadius (Nat.card k) := by
  refine le_antisymm ?_ (galois_lower_at N P z hK hp few hw nt fr hd card pow eq c unr pure all ev)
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
  exact galois_weight_at N P z hK hp few hw nt fr (d := 1) one_pos (by rwa [pow_one])
    pow ⟨1,by simp⟩ c unr pure all ev

open PurityGeneralLinear FunctionFieldLFunctionRoots in
theorem galois_parabolic [CompactSpace (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)))]
    (N : NormalInclusion (Γ).subtype) (P : InvariantForm ρ)
    (z : adicCocycles κ.toRingHom (pull ρ (Γ).subtype))
    (hK : B.IsFunField k K) (hp : ℓ ≠ p) (few : Z.Finite)
    {a : GK K} (pow : ∀ x ∈ kSet (K := K) p, a x = x ^ Nat.card k)
    (c : PlaceContinuous κ.toRingHom ρ) (unr : ∀ g ∈ InertiaOff₂ Z, ρ g = 1)
    (pure : ∀ w, IsPlaceOff Z w → ∀ g, FrobAt g w → PureAt ρ g)
    (all : ∀ g : Γ, ∀ v : ClosureValuationSubring K, v ≠ ⊤ → InertAt g.val v →
      ExactAt z g)
    {l : ℂ} (ev : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ.toRingHom)
      (c.comp N.continuous) a) l (mkClass κ.toRingHom (pull ρ (Γ).subtype) z)) :
    ‖l‖ = middleRadius (Nat.card k) := by
  let S := (few.preimage (f := fun v : B.HPlace k K => v.val)
    Subtype.val_injective.injOn).toFinset
  have dense : Dense {b : GK K | ∃ v : B.HPlace k K, v ∉ S ∧
      ∃ w : ClosureValuationSubring K, below w = v.val ∧ FrobAt b w} :=
    dense_setOf_of_forall_frobAt hK S S.finite_toSet
      fun v hv w e b hb => ⟨v,hv,w,e,hb⟩
  obtain ⟨b,v,hv,w,e,fr⟩ := dense.nonempty
  have hw : below w ∉ Z := by
    rw [e]
    have mv : v ∈ S ↔ v.val ∈ Z := Set.Finite.mem_toFinset _
    exact mt mv.mpr hv
  have nt : below w ≠ ⊤ := by rw [e]; exact v.2.2
  have hd := place_deg_pos_of_isFunField (Fact.out : p.Prime) hK v
  have eq := powers_geometric a pow b v.deg (constants_at hK e fr)
  exact galois_weight_at N P z hK hp few hw nt fr hd (card_at (t := p) hK e) pow
    ⟨⟨_,eq⟩,(inv_mul_cancel_right _ _).symm⟩ c unr pure all ev

open Lean in
run_cmd do
  for name in [``marked_tower, ``marked_curve, ``cover_weights_off,
      ``galois_lower_at, ``galois_lower_local, ``galois_local_weight, ``galois_parabolic] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
