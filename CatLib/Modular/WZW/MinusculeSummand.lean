/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:08:47 +08:00
-/
module

public import CatLib.Modular.WZW.HighestTensorCoefficient
public import CatLib.Modular.WZW.ClosedModule

/-! # An upper bound for products with a minuscule factor

Every simple subobject of such a tensor product has a highest degree
obtained by adding an orbit weight to the highest degree on the left.
This applies to the first wall as well as the interior.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ}
local notation "D" => t.quantumDatum k

/-- A nonzero homogeneous vector in the chosen simple killed by all
raising powers is on its highest line. -/
theorem degree_of_killed (a : Weight t k) {x : a.alcoveModule.obj.V} {d : Fin t.rank → ℤ}
    (hx : a.alcoveModule.p.proj d x = x) (hn : x ≠ 0)
    (he : ∀ i n, 0 < n → a.alcoveModule.obj.ρ (dp (D) .pos i n) x = 0) :
    d = a.degree := by
  have hi (i) : a.alcoveModule.HighestAt i d x :=
    ⟨a.alcoveModule_integral d x hx, he i⟩
  let b := fun i => (d i).toNat
  have hb : (fun i => (b i : ℤ)) = d :=
    funext fun i => Int.toNat_of_nonneg ((hi i).nonneg hn)
  have hl : t.level b ≤ k := by
    have e := a.levelBound.of_proj hx hn
    rw [← hb, t.signedLevel_cast] at e
    exact_mod_cast e
  have hg : GradedHighest b a.alcoveModule x :=
    ⟨⟨⟨a.alcoveModule.hasWeight_of_proj (hb.symm ▸ hx), he⟩,
      fun i => (hi i).lower_zero (m := b i) (congrFun hb i).symm⟩,hn,hb.symm ▸ hx⟩
  have eu := a.label_unique (b := ⟨b,hl⟩) a.alcoveVector_highest hg
  exact hb.symm.trans (congrArg degree eu.symm)

/-- At least one right coefficient is a nonzero vector on the left
highest line. No hypothesis is needed on the right module. -/
theorem highest_tensor_coeff (a : Weight t k) {Y : t.WeightModules k}
    {m : Fin t.rank → ℕ} {v : (a.alcoveModule.tensor Y).obj.V}
    (hv : GradedHighest m (a.alcoveModule.tensor Y) v) :
    ∃ j : Y.Index, (fun i => (m i : ℤ)) = a.degree + Y.p.degree j ∧
      ∃ z : ℂ, z ≠ 0 ∧ rightCoeff a.alcoveModule Y v j = z • a.alcoveVector := by
  obtain ⟨j,hn,hx,he⟩ := highest_rightCoeff hv
  have eq := a.degree_of_killed hx hn he
  rw [eq] at hx
  obtain ⟨z,hz⟩ := a.highest_line a.alcoveVector_highest (rightCoeff a.alcoveModule Y v j)
  rw [hx] at hz
  exact ⟨j,sub_eq_iff_eq_add.mp eq,z,fun h => hn (by rw [hz,h,zero_smul]),hz⟩

variable (hk : 1 ≤ k) (a b : Weight t k) (hb : b.IsMinuscule) (c : Weight t (k+1))
local notation "H" => c.closedModule hk ⟶ a.integrableModule ⊗ b.integrableModule

/-- Evaluate a morphism on the highest vector in the orbit model on the right. -/
def minusculeImage (f : H) :
    (a.alcoveModule.tensor (b.minusculeModule hb)).obj.V :=
  (f.hom ≫ (whiskerLeftIso a.alcoveModule (b.simpleIsoMinuscule b.realizable hb)).hom).val.hom.hom
    (c.closedVector hk)

theorem minusculeImage_highest (f : H) (hf : f ≠ 0) :
    GradedHighest c.val (a.alcoveModule.tensor (b.minusculeModule hb))
      (minusculeImage hk a b hb c f) := by
  let e : (a.integrableModule ⊗ b.integrableModule).obj ≅
      a.alcoveModule.tensor (b.minusculeModule hb) :=
    whiskerLeftIso a.alcoveModule (b.simpleIsoMinuscule b.realizable hb)
  let g := f.hom ≫ e.hom
  have ng : g ≠ 0 := by
    intro hz
    apply hf
    apply (typeOne (D)).ι.map_injective
    rw [Functor.map_zero]
    change f.hom = 0
    exact (cancel_mono e.hom).mp (hz.trans (by simp))
  let F := WeightModule.forget (D) ⋙ FiniteModuleRep.forget ℂ (t.restricted k)
  have : Mono g := mono_of_nonzero_from_simple ng
  have inj : Function.Injective g.val.hom.hom :=
    (ModuleCat.mono_iff_injective (F.map g)).mp inferInstance
  exact (c.closedVector_highest hk).map g
    (fun h => (c.closedVector_highest hk).ne_zero (inj (h.trans (map_zero _).symm)))

include hb in
/-- A minuscule step may only add a weight of the actual Weyl orbit. -/
theorem minuscule_summand (f : H) (hf : f ≠ 0) :
    ∃ ν : b.Orbit, c.degree = a.degree + t.dynkinCoordinates ν.val := by
  obtain ⟨ν,e,_⟩ := a.highest_tensor_coeff (minusculeImage_highest hk a b hb c f hf)
  exact ⟨ν,e⟩

end CatLib.WZW.Weight
