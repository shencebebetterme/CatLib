/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:05:40 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootEquivalence

/-! # Simple objects of the cyclic root cover

The phase is itself an endomorphism in the cover. Schur's lemma makes
it a scalar on every simple, yielding exactly `2N` lifts per simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootCover

open CategoryTheory Limits
open QuarterCover (phase)
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N : ℕ} [NeZero N]
local notation "μ" => rootsOfUnity (2 * N) ℂ

/-- Each phase embeds a fully faithful copy of the base. -/
def uniformFunctor (z : μ) : C ⥤ Cover C N where
  obj := uniform z
  map {X Y} f := ⟨f, (hom_iff (A := uniform z X) (B := uniform z Y) _).mpr (by
    rw [uniform_phase, uniform_phase, Linear.comp_smul, Linear.smul_comp]
    change _ • (f ≫ 𝟙 Y) = _ • (𝟙 X ≫ f)
    rw [Category.comp_id, Category.id_comp])⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (z : μ) : (uniformFunctor (C := C) z).Faithful where
  map_injective h := congrArg Subtype.val h

instance (z : μ) : (uniformFunctor (C := C) z).Full where
  map_surjective f := ⟨f.1, Subtype.ext rfl⟩

instance (z : μ) : (uniformFunctor (C := C) z).PreservesMonomorphisms where
  preserves f _ := (forget C N).mono_of_mono_map (show Mono f from inferInstance)

instance (z : μ) : (uniformFunctor (C := C) z).Additive where
  map_add := by intros; rfl

theorem simple_of_underlying (A : Cover C N) [Simple A.obj] : Simple A :=
  @Functor.simple_of_simple_obj _ _ _ _ _ _ (forget C N) _ _ _ _ _ (inferInstanceAs (Simple A.obj))

instance uniform_simple (z : μ) (X : C) [Simple X] : Simple (uniform z X) :=
  @simple_of_underlying C _ _ _ N _ _ (inferInstanceAs (Simple X))

/-- A simple lift has a scalar phase, a `2N`-th root of unity. -/
theorem exists_phase (A : Cover C N) [Simple A] :
    ∃ z : μ, phase A.lift = z.val.val • 𝟙 A.obj := by
  let : FiniteDimensional ℂ (A ⟶ A) :=
    FiniteDimensional.of_injective ((forget C N).mapLinearMap ℂ) (forget C N).map_injective
  let t : A ⟶ A := ⟨phase A.lift, (hom_iff _).mpr rfl⟩
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ t
  have e : phase A.lift = c • 𝟙 A.obj := congrArg Subtype.val hc.symm
  have hn : 𝟙 A.obj ≠ 0 := fun h => id_nonzero A (Subtype.ext h)
  have hc' : c ^ (2 * N) = 1 := by
    apply smul_left_injective ℂ hn
    have h := A.order
    rw [e] at h
    change (c • (1 : End A.obj)) ^ (2 * N) = 1 at h
    rw [smul_pow, one_pow] at h
    exact (congrArg End.asHom h).trans (one_smul ℂ (𝟙 A.obj)).symm
  exact ⟨rootsOfUnity.mkOfPowEq c hc', e⟩

theorem exists_uniform_iso (A : Cover C N) [Simple A] :
    ∃ z : μ, Nonempty (A ≅ uniform z A.obj) := by
  obtain ⟨z,h⟩ := exists_phase A
  exact ⟨z,⟨isoMk (Iso.refl _) ((hom_iff _).mpr (by rw [uniform_phase, h]; simp))⟩⟩

theorem simple_underlying (A : Cover C N) [Simple A] : Simple A.obj := by
  obtain ⟨z,⟨e⟩⟩ := exists_uniform_iso A
  have : Simple ((uniformFunctor z).obj A.obj) := Simple.of_iso e.symm
  exact (uniformFunctor z).simple_of_simple_obj _

variable (C N)

/-- The simple classes are labeled by phases and simple classes of the base. -/
def simpleEquiv : (μ × SimpleClass C) ≃ SimpleClass (Cover C N) := by
  apply Equiv.ofBijective (fun p => SimpleClass.of (uniform p.1 p.2.rep))
  constructor
  · rintro ⟨b,i⟩ ⟨c,l⟩ he
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp he
    let f : i.rep ≅ l.rep := (forget C N).mapIso e
    have hc : c.val.val • f.hom = b.val.val • f.hom := by
      have hc := (hom_iff _).mp e.hom.2
      rw [uniform_phase, uniform_phase, Linear.comp_smul, Linear.smul_comp] at hc
      change c.val.val • (f.hom ≫ 𝟙 l.rep) = b.val.val • ((𝟙 i.rep) ≫ f.hom) at hc
      simpa using hc
    have ne : f.hom ≠ 0 := by
      intro z
      exact id_nonzero i.rep (by simpa [z] using f.hom_inv_id.symm)
    have bc : b = c := Subtype.ext (Units.ext (smul_left_injective ℂ ne hc).symm)
    have ik : i = l := by
      simpa using (SimpleClass.of_eq_iff.mpr ⟨f⟩ : SimpleClass.of i.rep = .of l.rep)
    exact Prod.ext bc ik
  · intro i
    obtain ⟨z,⟨e⟩⟩ := exists_uniform_iso i.rep
    have := simple_underlying i.rep
    let l := SimpleClass.of i.rep.obj
    have : Simple ((uniformFunctor z).obj l.rep) := uniform_simple z l.rep
    exact ⟨⟨z,l⟩,(SimpleClass.of_eq_iff.mpr ⟨(uniformFunctor z).mapIso
      (SimpleClass.repOfIso i.rep.obj) ≪≫ e.symm⟩).trans i.of_rep⟩

/-- The rank of the root cover is `2N` times the original rank. -/
theorem rank : Nat.card (SimpleClass (Cover C N)) = 2 * N * Nat.card (SimpleClass C) := by
  rw [← Nat.card_congr (simpleEquiv C N), Nat.card_prod, Complex.card_rootsOfUnity]

end CatLib.RootCover
