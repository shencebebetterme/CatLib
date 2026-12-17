/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:18:40 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MaximalMonoRestriction
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! # Injective envelopes in Grothendieck abelian categories

Starting with an embedding X ↪ J into an injective, choose a maximal
essential extension L inside J. To see that L is injective, quotient J
by a maximal subobject disjoint from L. This gives another essential
extension of L which embeds back into J, so maximality makes L a retract.

This is the injective-hull step in the proof of EGNO 1.9.15.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false

universe w
variable {D : Type*} [Category* D] [Abelian D] {X L J : D}

/-- If g annihilates j and is monic on i, the two subobjects are disjoint. -/
private lemma mono_mod_of_comp_zero {Y : D} (i : L ⟶ J) [Mono i] (j : X ⟶ J) [Mono j]
    (g : J ⟶ Y) [Mono (i ≫ g)] (hz : j ≫ g = 0) : Mono (j ≫ cokernel.π i) := by
  apply Preadditive.mono_of_cancel_zero
  intro T t h
  let a := Abelian.monoLift i (t ≫ j) (by rwa [Category.assoc])
  have e : a ≫ i = t ≫ j := Abelian.monoLift_comp _ _ _
  have ha : a = 0 := by
    apply (cancel_mono (i ≫ g)).mp
    rw [← Category.assoc, e, Category.assoc, hz, comp_zero, zero_comp]
  exact (cancel_mono j).mp (by rw [← e, ha, zero_comp, zero_comp])

/-- If postcomposition does not enlarge the kernel of an epimorphism,
the second map is monic. Pull back the epimorphism to test this. -/
private lemma mono_of_kernel_unchanged {Q Y : D} (q : J ⟶ Q) [Epi q] (g : Q ⟶ Y)
    (h : kernel.ι (q ≫ g) ≫ q = 0) : Mono g := by
  apply Preadditive.mono_of_cancel_zero
  intro T t ht
  apply (cancel_epi (pullback.fst t q)).mp
  rw [pullback.condition, comp_zero]
  have hz : pullback.snd t q ≫ q ≫ g = 0 := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc, ht, comp_zero]
  rw [← kernel.lift_ι (q ≫ g) _ hz, Category.assoc, h, comp_zero]

variable [IsGrothendieckAbelian.{w} D]

/-- Kill a maximal subobject disjoint from L. Its quotient Q contains L
essentially, in the sense that any map monic on L is monic on Q. -/
theorem exists_essential_quotient (i : L ⟶ J) [Mono i] :
    ∃ (Q : D) (q : J ⟶ Q), Epi q ∧ Mono (i ≫ q) ∧
      ∀ (Y : D) (f : Q ⟶ Y), Mono ((i ≫ q) ≫ f) → Mono f := by
  let p := cokernel.π i
  obtain ⟨K, _, hK, hmax⟩ := maximal_mono_restriction (· = p)
    (Subobject.mk (0 : (0 : D) ⟶ J)) (fun g _ => mono_restrict_mk _ g)
  have hk : Mono (K.arrow ≫ p) := hK p rfl
  let q := cokernel.π K.arrow
  refine ⟨_, q, inferInstance, mono_mod_of_comp_zero K.arrow i p (cokernel.condition _), ?_⟩
  intro Y f hf
  have : Mono (i ≫ q ≫ f) := by rwa [← Category.assoc]
  have := mono_mod_of_comp_zero i _ (q ≫ f) (kernel.condition _)
  have le : K ≤ Subobject.mk (kernel.ι (q ≫ f)) :=
    Subobject.le_mk_of_comm
      (kernel.lift _ K.arrow (by rw [← Category.assoc, show K.arrow ≫ q = 0 from
        cokernel.condition _, zero_comp])) (kernel.lift_ι _ _ _)
  have ge : Subobject.mk (kernel.ι (q ≫ f)) ≤ K :=
    hmax (by intro g hg; subst g; exact mono_restrict_mk _ _) le
  apply mono_of_kernel_unchanged q
  rw [← Subobject.ofMkLE_arrow ge, Category.assoc, show K.arrow ≫ q = 0 from
    cokernel.condition _, comp_zero]

/-- Every object of a Grothendieck abelian category has an injective envelope. -/
theorem exists_injective_envelope (X : D) :
    ∃ (I : D) (i : X ⟶ I), Injective I ∧ Mono i ∧
      ∀ (Y : D) (f : I ⟶ Y), Mono (i ≫ f) → Mono f := by
  let J := Injective.under X
  let x : X ⟶ J := Injective.ι X
  obtain ⟨L,le,hL,hmax⟩ := maximal_mono_restriction (fun f : J ⟶ J => Mono (x ≫ f))
    (Subobject.mk x) (fun g _ => mono_restrict_mk _ g)
  let i := Subobject.ofMkLE x L le
  have hi : i ≫ L.arrow = x := Subobject.ofMkLE_arrow _
  refine ⟨L, i, ?_, inferInstance, ?_⟩
  · obtain ⟨Q,q,_,he,ess⟩ := exists_essential_quotient L.arrow
    let e := L.arrow ≫ q
    let g := Injective.factorThru L.arrow e
    have hg : e ≫ g = L.arrow := Injective.comp_factorThru _ _
    have : Mono g := ess J g (by change Mono (e ≫ g); rw [hg]; infer_instance)
    have le' : L ≤ Subobject.mk g := Subobject.le_mk_of_comm e hg
    have ge : Subobject.mk g ≤ L := by
      refine hmax ?_ le'
      intro f hf
      have : Mono (g ≫ f) := ess J _ (by
        change Mono (e ≫ g ≫ f)
        rw [← Category.assoc, hg]
        exact hL f hf)
      exact mono_restrict_mk _ _
    let r := q ≫ Subobject.ofMkLE g L ge
    have hr : L.arrow ≫ r = 𝟙 _ := by
      apply (cancel_mono L.arrow).mp
      simp only [r, Category.assoc, Subobject.ofMkLE_arrow, Category.id_comp]
      exact (Category.assoc _ _ _).symm.trans hg
    constructor
    intro A B a b hb
    exact ⟨Injective.factorThru (a ≫ L.arrow) b ≫ r, by
      rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, hr, Category.comp_id]⟩
  · intro Y f hf
    let a := Injective.factorThru x (i ≫ f)
    let b := Injective.factorThru (f ≫ a) L.arrow
    have hb : L.arrow ≫ b = f ≫ a := Injective.comp_factorThru _ _
    have hx : x ≫ b = x := by
      calc
        x ≫ b = i ≫ L.arrow ≫ b := by rw [← Category.assoc, hi]
        _ = x := by rw [hb, ← Category.assoc]; exact Injective.comp_factorThru _ _
    have m := hL b (by rw [hx]; infer_instance)
    rw [hb] at m
    exact mono_of_mono f a

end CatLib
