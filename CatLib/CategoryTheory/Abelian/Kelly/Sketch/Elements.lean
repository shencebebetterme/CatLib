/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:40:03 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Cokernel


/-! # Testing a cokernel in the opposite module category on elements
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

variable {k} {A B Q : ModuleCat.{u} k}

def vector (x : B) : ModuleCat.of k k ⟶ B :=
  ModuleCat.homEquiv.symm (LinearMap.id.smulRight x)

theorem vector_apply (x : B) (a : k) : vector x a = a • x := rfl

theorem vector_comp (x : B) (f : B ⟶ A) : vector x ≫ f = vector (f x) :=
  ModuleCat.hom_ext (LinearMap.ext fun a => map_smul f.hom a x)

/-- Opposite cokernels are module kernels, including the uniqueness of
the lift. -/
theorem op_coker_iff (f : B ⟶ A) (p : Q ⟶ B) :
    Coker f.op p.op ↔ ∀ x : B, f x = 0 → ∃! y : Q, p y = x := by
  constructor
  · intro h x hx
    have e : f.op ≫ (vector x).op = 0 := by
      apply Quiver.Hom.unop_inj
      change vector x ≫ f = 0
      rw [vector_comp,hx]
      exact ModuleCat.hom_ext (LinearMap.ext fun a => smul_zero a)
    obtain ⟨b,hb,u⟩ := h _ _ e
    have he : b.unop ≫ p = vector x := congrArg Quiver.Hom.unop hb
    refine ⟨b.unop 1,?_,fun y hy => ?_⟩
    · change (b.unop ≫ p) 1 = x
      rw [he,vector_apply,one_smul]
    · have ey := u (vector y).op (by
        apply Quiver.Hom.unop_inj
        change vector y ≫ p = vector x
        rw [vector_comp,hy])
      change y = b.unop 1
      rw [← ey]
      exact (one_smul k y).symm
  · intro h Z a ha
    have hz : a.unop ≫ f = 0 := congrArg Quiver.Hom.unop ha
    have hl (z : Z.unop) : ∃! y : Q, p y = a.unop z :=
      h _ (show (a.unop ≫ f) z = 0 by rw [hz]; rfl)
    choose b hb u using fun z => show ∃ y, p y = a.unop z ∧ ∀ t, p t = a.unop z → t = y from hl z
    let t : Z.unop ⟶ Q := ModuleCat.homEquiv.symm {
      toFun := b
      map_add' x y := (u _ _ (by rw [map_add,hb,hb,map_add])).symm
      map_smul' a x := (u _ _ (by rw [map_smul,hb,map_smul]; rfl)).symm }
    refine ⟨t.op,Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext hb)),?_⟩
    intro c hc
    have h' : c.unop ≫ p = a.unop := congrArg Quiver.Hom.unop hc
    apply Quiver.Hom.unop_inj
    refine ModuleCat.hom_ext (LinearMap.ext fun z => u z _ ?_)
    exact congrArg (fun g => ModuleCat.Hom.hom g z) h'

variable {I : Type u} (r : I → Relation X) (H : Psh k X)

/-- Orthogonality to a relation map is the usual kernel condition at
the three objects of the relation. -/
theorem local_iff : models k r H ↔ Respects r H.obj.rightOp := by
  rw [models_iff]
  constructor
  · intro h i
    apply (op_coker_iff (H.obj.map (r i).f.op) (H.obj.map (r i).p.op)).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := (evaluate (r i).B H).surjective x
    obtain ⟨b,hb,u⟩ := h i a (by
      apply (evaluate (r i).A H).injective
      rw [evaluate_left,hx,map_zero])
    refine ⟨evaluate _ H b,by dsimp only; rw [← evaluate_left,hb],fun y hy => ?_⟩
    obtain ⟨c,rfl⟩ := (evaluate (r i).Q H).surjective y
    rw [← evaluate_left] at hy
    exact congrArg (evaluate _ H) (u c ((evaluate _ H).injective hy))
  · intro h i a ha
    obtain ⟨b,hb,u⟩ := (op_coker_iff (H.obj.map (r i).f.op) (H.obj.map (r i).p.op)).mp
      (h i) (evaluate _ H a) (by rw [← evaluate_left,ha,map_zero])
    refine ⟨(evaluate _ H).symm b,?_,fun c hc => ?_⟩
    · apply (evaluate _ H).injective
      rw [evaluate_left,LinearEquiv.apply_symm_apply,hb]
    · apply (evaluate _ H).injective
      rw [LinearEquiv.apply_symm_apply]
      exact u _ (by dsimp only; rw [← evaluate_left,hc])

end CatLib.Kelly.Sketch
