/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:00:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.EdgeResolution
public import CatLib.FusionCategory.Frobenius.BundleSplit
public import CatLib.FusionCategory.Frobenius.ContractionChain

/-! # Realizing open contractions by tested ribbon morphisms -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    [BraidedCategory C]
open scoped MonoidalCategory
open Function Bundle
variable {E : Type} [DecidableEq E] {D : E → Type}
    (p : PivotalStructure C) (R : ExtraArrows C) (w : AbsoluteValue k ℝ≥0)
    (Z : ∀ e, Bundle C (D e))

def Tested (a b : Bundle C (Labels D)) (f : Table D k) :=
  ∃ F : a.obj ⟶ b.obj, Expansion p R w a.tag b.tag F ∧
    ∀ x y, a.col y ≫ F ≫ b.row x = f x y • 𝟙 (𝟙_ C)

def Realizes (O I : Finset E) (f : Table D k) : Prop :=
  ∃ a b, Built Z I a ∧ Built Z O b ∧ Tested p R w a b f

variable {p R w Z} {O I U V : Finset E} {f g : Table D k} {δ : k}

omit [DecidableEq E] in
theorem Tested.move {a b a' b' : Bundle C (Labels D)}
    (h : Tested p R w a b f) (ha : Same a a') (hb : Same b b') :
    Tested p R w a' b' f := by
  obtain ⟨F,hF,ht⟩ := h
  obtain ⟨e,he,hc,_⟩ := ha.symm
  obtain ⟨d,hd,_,hr⟩ := hb
  refine ⟨_,(Expansion.move he).comp (hF.comp (Expansion.move hd)),fun x y => ?_⟩
  rw [Category.assoc,Category.assoc,hr,← Category.assoc,hc,ht]

namespace Realizes

theorem scalar {t : k} (ht : w t ≤ 1) :
    Realizes p R w Z ∅ ∅ (fun _ _ => t) := by
  refine ⟨_,_,.empty,.empty,_,(Expansion.id .one).scale ht,fun x y => ?_⟩
  dsimp only [Bundle.empty]
  rw [Category.id_comp,Category.comp_id]

theorem scale {t : k} (ht : w t ≤ 1) (h : Realizes p R w Z O I f) :
    Realizes p R w Z O I (t • f) := by
  obtain ⟨a,b,ha,hb,F,hF,hf⟩ := h
  refine ⟨_,_,ha,hb,_,hF.scale ht,fun x y => ?_⟩
  rw [Linear.smul_comp,Linear.comp_smul,hf,smul_smul]
  rfl

theorem closed (hw : IsNonarchimedean w) (hL : IntegralLinks k p R)
    (h : Realizes p R w Z ∅ ∅ f) (x y : Labels D) : w (f x y) ≤ 1 := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨F,hF,hf⟩ := h.move ha.closed hb.closed
  apply Expansion.bound hw hL
  have eq := hf x y
  dsimp only [Bundle.empty] at eq
  rw [Category.id_comp,Category.comp_id] at eq
  rw [← eq]
  exact hF

variable [∀ e, Fintype (D e)]

theorem join (e : E) (ht : ∀ u : 𝟙_ C ⟶ (Z e).obj,
      u ≫ (∑ i, (Z e).row i ≫ (Z e).col i) = u)
    (ho : e ∈ O) (hi : e ∈ V) (hu : Disjoint (O.erase e) U) (hv : Disjoint I (V.erase e))
    (hf : Realizes p R w Z O I f) (hg : Realizes p R w Z U V g) :
    Realizes p R w Z (O.erase e ∪ U) (I ∪ V.erase e) (Contraction.join e f g) := by
  obtain ⟨a,b,ha,hb,hf⟩ := hf
  obtain ⟨d,c,hd,hc,hg⟩ := hg
  obtain ⟨b',hb',h₁⟩ := hb.split ho
  obtain ⟨d',hd',h₂⟩ := hd.split_left hi
  obtain ⟨F,hF,htF⟩ := hf.move (.refl _) h₁
  obtain ⟨G,hG,htG⟩ := hg.move h₂ (.refl _)
  refine ⟨_,_,ha.prod hv hd',hb'.prod hu hc,_,hF.join hG,fun x y => ?_⟩
  refine glue_sum F G (a.col y) (d'.col y) (b'.row x) (c.row x) (Z e).col (Z e).row ht
    (fun i => f (update x e i) y) (fun i => g x (update y e i)) ?_ ?_
  · intro i
    simpa only [Bundle.prod,port,update_self,(hb'.miss (Finset.notMem_erase _ _) x i).2]
      using htF (update x e i) y
  · intro i
    simpa only [Bundle.prod,port,update_self,(hd'.miss (Finset.notMem_erase _ _) y i).1]
      using htG x (update y e i)

variable [IsAlgClosed k]

theorem loop (e : E) (hz : Resolved p R w δ (Z e))
    (ho : e ∈ O) (hi : e ∈ I) (hf : Realizes p R w Z O I f) :
    Realizes p R w Z (O.erase e) (I.erase e) (δ • Contraction.loop e f) := by
  obtain ⟨a,b,ha,hb,hf⟩ := hf
  obtain ⟨a',ha',h₁⟩ := ha.split hi
  obtain ⟨b',hb',h₂⟩ := hb.split ho
  obtain ⟨F,hF,htF⟩ := hf.move h₁ h₂
  refine ⟨_,_,ha',hb',_,(hF.comp (hz.projector.left b'.tag)).trace,fun x y => ?_⟩
  refine loop_sum p F (a'.col y) (b'.row x) (Z e).col (Z e).row δ
    (fun i => f (update x e i) (update y e i)) ?_
  intro i
  simpa only [Bundle.prod,port,update_self,(hb'.miss (Finset.notMem_erase _ _) x i).2,
    (ha'.miss (Finset.notMem_erase _ _) y i).1] using htF (update x e i) (update y e i)

end Realizes

variable [∀ e, Fintype (D e)] [IsAlgClosed k] {A : Atoms D k}

theorem Diagram.realizes (hz : ∀ e, Resolved p R w δ (Z e))
    (ha : ∀ O I f, A O I f → Realizes p R w Z O I f) (h : Diagram A δ w O I f) :
    Realizes p R w Z O I f := by
  induction h with
  | atom a _ => exact ha _ _ _ a
  | scalar h => exact Realizes.scalar h
  | scale h _ ih => exact ih.scale h
  | join e ho hi hu hv _ _ ih jh => exact ih.join e (hz e).total ho hi hu hv jh
  | loop e ho hi _ ih => exact ih.loop e (hz e) ho hi

theorem closed_of_links (hw : IsNonarchimedean w) (hL : IntegralLinks k p R)
    (hz : ∀ e, Resolved p R w δ (Z e))
    (ha : ∀ O I f, A O I f → Realizes p R w Z O I f) :
    Closed A δ w :=
  fun _ h => (h.realizes hz ha).closed hw hL
end CatLib.Frobenius.Contraction
