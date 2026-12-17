/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:10:22 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.SpinExtension
public import CatLib.FusionCategory.ModularHeight.SpinBoson
public import CatLib.FusionCategory.ModularHeight.UnitVacuum

/-! # The adjoint algebra in the local category of the symplectic current

Choose an actual extension of the regular algebra, retaining the map into
the adjoint algebra. Its endomorphisms over the current are determined by
their restrictions to the two orbits in the vacuum branching rule.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour
open CategoryTheory MonoidalCategory Limits FusionCenter MonObj ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts regular
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

variable {A : S} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A) (i : T ⟶ A) [IsMonHom i]

local notation:max "V " a:max => SimpleClass.rep (labels a)
local notation "v" => (biprod.inr : J.rep ⟶ T)

include ha i in
private theorem action_mono : Mono (A ◁ (v ≫ i) ≫ μ[A]) := by
  let := regular_etale.splitMono i ha.not_isZero
  have nz : v ≫ i ≠ 0 := by
    intro z
    have eq : v = 0 := (cancel_mono i).mp (z.trans (zero_comp ..).symm)
    exact id_nonzero J.rep (by rw [← biprod.inr_snd (X := 𝟙_ S), eq, zero_comp])
  let := ha.1.1
  let := isIso_mul_of_invertible ha J_invertible (v ≫ i) nz
  have eq : A ◁ (v ≫ i) ≫ μ[A] = (β_ A J.rep).hom ≫ (v ≫ i) ▷ A ≫ μ[A] := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, IsCommMonObj.mul_comm]
  rw [eq]
  infer_instance

include ha i in
private theorem vanishes_on_orbit (z : A ⟶ A)
    (comm : z ▷ T ≫ A ◁ i ≫ μ[A] = (A ◁ i ≫ μ[A]) ≫ z)
    (a : Label) (f : V a ⟶ A) (hf : f ≠ 0) (van : f ≫ z = 0)
    (b : Label) (hb : b = a ∨ b = flip a)
    (one : Module.finrank ℂ (V b ⟶ A) = 1) (g : V b ⟶ A) : g ≫ z = 0 := by
  suffices h : ∃ d : V b ⟶ A, d ≠ 0 ∧ d ≫ z = 0 by
    obtain ⟨d,hd,zero⟩ := h
    obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one one hd g
    rw [Linear.smul_comp, zero, smul_zero]
  rcases hb with rfl | rfl
  · exact ⟨f,hf,van⟩
  let e := (J_tensor a).some.symm ≪≫ β_ J.rep (V a)
  let := mono_of_nonzero_from_simple hf
  let := J_invertible.isEquivalence_tensorRight
  let : Mono (f ▷ J.rep) := (tensorRight J.rep).map_mono f
  let := action_mono ha i
  let d := e.hom ≫ f ▷ J.rep ≫ A ◁ (v ≫ i) ≫ μ[A]
  refine ⟨d, ?_, ?_⟩
  · let : Mono d := by unfold d; infer_instance
    exact fun hz => id_nonzero (V (flip a)) ((cancel_mono d).mp (by rw [Category.id_comp,hz,zero_comp]))
  · unfold d
    rw [whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (A ◁ i), ← comm, whisker_exchange_assoc, ← comp_whiskerRight_assoc, van]
    simp

include ha i in
private theorem end_le [IsCommMonObj A] (e : A ≅ adjointCarrier) :
    Module.finrank ℂ (LocalModules.ofExtension i ⟶ LocalModules.ofExtension i) ≤ 2 := by
  let M := LocalModules.ofExtension i
  let U := LocalModules.forget T
  let L : (M ⟶ M) →ₗ[ℂ] (A ⟶ A) := U.mapLinearMap ℂ
  have d (a : Label) : Module.finrank ℂ (V a ⟶ A) =
      if a = empty ∨ a = rectangle ∨ a = adjointWeight ∨ a = adjointComplement then 1 else 0 :=
    (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq.trans (adjointCarrier_finrank a)
  have d₀ : Module.finrank ℂ (V empty ⟶ A) = 1 := by rw [d]; decide
  have d₁ : Module.finrank ℂ (V adjointWeight ⟶ A) = 1 := by rw [d]; decide
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.zero_lt_one.trans_eq d₀.symm)
  obtain ⟨g,hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.zero_lt_one.trans_eq d₁.symm)
  let l := ((Linear.leftComp ℂ A f).prod (Linear.leftComp ℂ A g)).comp L
  have inj : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).mpr
    intro z hz
    have hz₀ : f ≫ L z = 0 := congrArg Prod.fst hz
    have hz₁ : g ≫ L z = 0 := congrArg Prod.snd hz
    have comm : L z ▷ T ≫ A ◁ i ≫ μ[A] = (A ◁ i ≫ μ[A]) ≫ L z := z.hom.h
    apply U.map_injective
    rw [Functor.map_zero]
    change L z = 0
    apply hom_ext_from_simple ℂ
    intro k u
    obtain ⟨a,rfl⟩ := labels.surjective k
    rw [comp_zero]
    by_cases zero : u = 0
    · rw [zero,zero_comp]
    have pos : 0 < Module.finrank ℂ (V a ⟶ A) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨u,zero⟩
    rw [d] at pos
    split at pos
    · rename_i h
      have one : Module.finrank ℂ (V a ⟶ A) = 1 := by rw [d, ite_eq_left h]
      rcases h with h | h | h | h
      · exact vanishes_on_orbit ha i _ comm empty f hf hz₀ a (.inl h) one u
      · exact vanishes_on_orbit ha i _ comm empty f hf hz₀ a (.inr (h.trans flip_empty.symm)) one u
      · exact vanishes_on_orbit ha i _ comm adjointWeight g hg hz₁ a (.inl h) one u
      · exact vanishes_on_orbit ha i _ comm adjointWeight g hg hz₁ a (.inr h) one u
    · exact (lt_irrefl _ pos).elim
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod, d₀, d₁] at le
  exact le

/-- The extension obtained from the spin quotient is proper. Keeping the
algebra map records the actual unit of the algebra in local modules. -/
theorem exists_proper_extension :
    ∃ (A : S) (_ : MonObj A) (i : T ⟶ A), IsMonHom i ∧
      IsConnectedEtaleAlgebraObject ℂ A ∧ ¬ IsIso i := by
  obtain ⟨Q, m, hq, h⟩ := Spin.spin_quotient
  obtain ⟨A, n, i, j, mi, mj, ha⟩ := Spin.join_etale hq
  exact ⟨A, n, i, mi, ha, Spin.proper_join hq ha i j h⟩

/-- The induced connected étale algebra in the condensed category has two
summands and its dimension is half the square root of the global dimension. -/
theorem exists_adjoint_local :
    ∃ (K : E.C) (_ : MonObj K), IsConnectedEtaleAlgebraObject ℂ K ∧
      Module.finrank ℂ (K ⟶ K) = 2 ∧
      fusionGlobalFPDim (C := E.C) ℂ = (2 * fusionFPDim ℂ K) ^ 2 := by
  obtain ⟨A,n,u,mu,hA,proper⟩ := exists_proper_extension
  obtain ⟨e⟩ := extension_iso_of_proper hA u proper
  let := regular_etale.1.1
  let := hA.1.1
  let B := LocalModules.fromExtension u
  let K : E.C := B.X
  let k : MonObj K := B.mon
  have hK : IsConnectedEtaleAlgebraObject ℂ K :=
    LocalModules.fromExtension_connectedEtale ℂ T u hA
  refine ⟨K,k,hK,le_antisymm (end_le hA u e) ?_,?_⟩
  · by_contra! low
    let := unit_isIso K hK (by omega)
    exact proper ((LocalModules.forget T).map_isIso η[K])
  · let := LocalModules.braidedFusion ℂ T regular_etale
    let := (LocalModules.braidedFusion ℂ T regular_etale).rigid
    have d : fusionFPDim ℂ adjointCarrier = fusionFPDim ℂ T * fusionFPDim ℂ K :=
      (fusionFPDim_iso ℂ e.symm).trans (LocalModules.fpDim_carrier ℂ T regular_etale B.X)
    change fusionGlobalFPDim (C := LocalModules T) ℂ = _
    rw [LocalModules.globalFPDim ℂ T regular_etale S_nondegenerate, adjointCarrier_half, d,
      regular_fpDim (Iso.refl T)]
    ring

end CatLib.WZW.SymplecticFour
