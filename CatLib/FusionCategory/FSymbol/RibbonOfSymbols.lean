/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:46:59 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.TwistOfSymbols
public import CatLib.TensorCategory.Rigidity.SimpleDuals
public import CatLib.TensorCategory.Ribbon.Closed
public import CatLib.TensorCategory.Ribbon.EquivalenceTransport

/-! # Ribbon structures from balanced scalar data

The vacuum channels detect the duality constraint. Naturalness extends
it to arbitrary finite sums. A linear braided equivalence preserves the
ribbon structures exactly when it matches the twist scalars on generators. -/

@[expose] public section
noncomputable section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory CatLib TensorCategory RibbonStructure
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k S : Type*} [Field k] [IsAlgClosed k] [Fintype S] {N : S → S → S → Prop}
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (P : Realization k C N) (p : P.Generates)
include p

omit [IsAlgClosed k] [BraidedCategory C] in
/-- Every simple has a dual label, with a vacuum channel in the product. -/
theorem dual_label {e : S} (ε : 𝟙_ C ≅ P.X e) (a : S) :
    ∃ b, N a b e ∧ Nonempty ((P.X a)ᘁ ≅ P.X b) := by
  have := P.simple p a
  have := CatLib.simple_rightDual k (P.X a)
  obtain ⟨b,⟨i⟩⟩ := Semisimple.exists_iso_of_simple
    (p.nonempty_decomposition P ((P.X a)ᘁ : C)).some
  refine ⟨b,?_,⟨i.symm⟩⟩
  by_contra h
  let j := whiskerLeftIso (P.X a) i.symm
  let f := ε.inv ≫ η_ (P.X a) ((P.X a)ᘁ : C) ≫ j.hom
  have z : f = 0 := by rw [P.eq_coeff_smul_v f,P.v_eq_zero _ _ _ h,smul_zero]
  apply FusionCategory.SimpleDuals.coevaluation_ne_zero (Y:=(P.X a)ᘁ) (id_nonzero (P.X a))
  apply (cancel_mono j.hom).mp
  apply (cancel_epi ε.inv).mp
  rw [Limits.zero_comp,Limits.comp_zero]
  exact z

theorem isRibbon_of_vacuum {e : S} (ε : 𝟙_ C ≅ P.X e) (t : BraidingTwist C)
    (h : ∀ a b, N a b e → P.twist t a = P.twist t b) : t.IsRibbon := by
  have simple (a : S) : t.ribbonObjects (P.X a) := by
    obtain ⟨b,ok,⟨i⟩⟩ := P.dual_label p ε a
    change (t.θ.hom.app (P.X a))ᘁ = t.θ.hom.app ((P.X a)ᘁ : C)
    erw [P.twist_app p, rightAdjointMate_smul_id, h a b ok]
    apply (cancel_mono i.hom).mp
    have nat : i.hom ≫ t.θ.hom.app (P.X b) = t.θ.hom.app ((P.X a)ᘁ : C) ≫ i.hom :=
      t.θ.hom.naturality i.hom
    erw [← nat,P.twist_app p,Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id]
  apply t.isRibbon_iff.mpr
  intro X
  apply (t.ribbonObjects_iff X).mpr
  apply p.map_ext (𝟭 C)
  intro a i
  have nat : i ≫ t.θ.hom.app X = t.θ.hom.app (P.X a) ≫ i := t.θ.hom.naturality i
  exact nat.trans (by rw [(t.ribbonObjects_iff _).mp (simple a)]; exact (t.dualComponent_natural i).symm)

theorem ribbon_injective :
    Function.Injective (fun r : RibbonStructure C => P.twist r.toBraidingTwist) := by
  intro r s h
  exact ext_twist (congrArg BraidingTwist.θ (P.twist_injective p h))

theorem existsUnique_ribbon {e : S} (ε : 𝟙_ C ≅ P.X e)
    {d : S → k} (nz : ∀ a, d a ≠ 0) (h : P.Balanced d)
    (v : ∀ a b, N a b e → d a = d b) :
    ∃! r : RibbonStructure C, P.twist r.toBraidingTwist = d := by
  obtain ⟨t,ht,_⟩ := P.existsUnique_twist p nz h
  have w := P.isRibbon_of_vacuum p ε t (by rw [ht]; exact v)
  exact ⟨⟨t,w⟩,ht,fun _ hr => P.ribbon_injective p (hr.trans ht.symm)⟩

variable {T D : Type*} [Fintype T] {M : T → T → T → Prop} [Category* D] [FusionCategory k D]
    [BraidedCategory D] (Q : Realization k D M) (q : Q.Generates)
    (E : LinearBraidedEquivalence k C D) (f : S → T)
    (i : ∀ a, E.equiv.functor.obj (P.X a) ≅ Q.X (f a))
include q i

/-- Compare all twist components by evaluating on the specified labels. -/
theorem map_twist_iff (r : RibbonStructure C) (s : RibbonStructure D) :
    (∀ X, E.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.equiv.functor.obj X)) ↔
      ∀ a, P.twist r.toBraidingTwist a = Q.twist s.toBraidingTwist (f a) := by
  let F := E.equiv.functor
  have comp (t : RibbonStructure C)
      (h : ∀ X, F.map (t.θ.hom.app X) = s.θ.hom.app (F.obj X)) (a : S) :
      P.twist t.toBraidingTwist a = Q.twist s.toBraidingTwist (f a) := by
    have := Q.simple q (f a)
    have nat : (i a).hom ≫ s.θ.hom.app (Q.X (f a)) =
        s.θ.hom.app (F.obj (P.X a)) ≫ (i a).hom := s.θ.hom.naturality (i a).hom
    erw [← h,P.twist_app p,Q.twist_app q,F.map_smul,F.map_id,Linear.smul_comp,
      Linear.comp_smul,Category.comp_id,Category.id_comp] at nat
    apply smul_left_injective k (id_nonzero (Q.X (f a)))
    apply (cancel_epi (i a).hom).mp
    simpa only [Linear.comp_smul,Category.comp_id] using nat.symm
  refine ⟨comp r,fun h => (pullback_eq_iff _ _ _).mp ?_⟩
  exact P.ribbon_injective p (funext fun a => (comp _ (s.map_pullback F) a).trans (h a).symm)

end FSymbol.Realization
