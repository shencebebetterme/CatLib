/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Slide

/-! # Naturality of a binary path projection on any third factor

Naturality across a right edge determines all coefficients recursively
from the matrix unit at the identity vertex.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path.Rows

open CategoryTheory MonoidalCategory MonoidalPreadditive Actions
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {M : Model C} {a b : Shape} {A B : C} (s : Rows M a A) (t : Rows M b B) (f : A ⟶ B)

private theorem move {X Y R W : C} (i : Y ⟶ A ⊗ W) (p : B ⊗ W ⟶ Y)
    (d : W ⟶ X ⊗ R) (e : X ⊗ R ⟶ W) (h : d ≫ e = 𝟙 _) :
    i ≫ f ▷ W ≫ p =
      (i ≫ A ◁ d ≫ (α_ A X R).inv) ≫ (f ▷ X) ▷ R ≫ ((α_ B X R).hom ≫ B ◁ e ≫ p) := by
  calc
    _ = i ≫ A ◁ (d ≫ e) ≫ f ▷ W ≫ p := by rw [h,whiskerLeft_id,Category.id_comp]
    _ = _ := by
      rw [MonoidalCategory.whiskerLeft_comp,Category.assoc (A ◁ _),whisker_exchange_assoc f e]
      monoidal

theorem expand {w : Rule} (s : Rows M a A w) (t : Rows M b B w) (f : A ⟶ B) (r : Color) (x x' y' : Label) (p q : Trail)
    (hr : rgt r x x') (hp : ok a x' y' p) (hq : ok b x' y' q) :
    s.inc x' y' p ≫ f ▷ M.V x' ≫ t.proj x' y' q =
    pool (slide false r a x x' y' p) (fun u =>
      pool (slide true r b x x' y' q) (fun v =>
       (w.value false r a x x' y' p u * w.value true r b x x' y' q v) • (M.rin r u.y y' ≫
        (s.inc x u.y u.p ≫ f ▷ M.V x ≫ t.proj x v.y v.p) ▷ M.gen r ≫ M.rout r v.y y'))) := by
  rw [move f _ _ _ _ (M.split r x x' hr),s.front _ _ _ _ _ hr hp,t.back _ _ _ _ _ hr hq,
    pool_comp]
  apply pool_eq
  intro i _
  rw [comp_pool,comp_pool]
  apply pool_eq
  intro j _
  simp only [Linear.comp_smul,Linear.smul_comp,mul_smul,comp_whiskerRight,Category.assoc]
  rw [smul_comm]

private theorem scalar_pool {α : Type*} (l : List α) (g : α → Z) {X Y : C} (h : X ⟶ Y) :
    val (accum l g) • h = pool l (fun i => val (g i) • h) := by
  rw [val_accum]
  exact pool_map (· • h) (zero_smul _ _) (fun _ _ => add_smul _ _ _) _ _

variable {z : Label} {input output : Trail}
    (hs : ok a 0 z input) (ht : ok b 0 z output)
    (rootEq : f ▷ M.V 0 = s.proj 0 z input ≫ t.inc 0 z output)

include hs ht rootEq in
/-- The scalar entries of the map at any endpoint of a right path. -/
theorem transport (l : Route) (hl : valid l) (y : Label) (p q : Trail)
    (hp : ok a (endAt l) y p) (hq : ok b (endAt l) y q) :
    s.inc (endAt l) y p ≫ f ▷ M.V (endAt l) ≫ t.proj (endAt l) y q =
      val (transfer a b z input output l y p q) • 𝟙 (M.V y) := by
  induction l generalizing y p q with
  | nil =>
    rw [endAt] at hp hq
    rw [endAt,rootEq,← Category.assoc,← Category.assoc,transfer]
    by_cases e : y = z
    · subst y
      rw [s.dual _ _ _ _ hp hs,Category.assoc,t.dual _ _ _ _ ht hq]
      by_cases u : p = input <;> by_cases v : q = output <;>
        simp [u,v,show output = q ↔ q = output from eq_comm,val,Z.one,Z.zero]
    rw [M.apart _ _ e (s.inc _ _ _ ≫ _)]
    simp [e,val,Z.zero]
  | cons w l ih =>
    obtain ⟨x',r⟩ := w
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hl
    rw [endAt,expand _ _ _ _ _ _ _ _ _ hl.2 hp hq, transfer,scalar_pool]
    apply pool_eq
    intro u hu
    rw [scalar_pool]
    apply pool_eq
    intro v hv
    simp only [standard]
    have fu := slide_ok _ _ _ _ _ _ _ _ hu
    have fv := slide_ok _ _ _ _ _ _ _ _ hv
    by_cases eq : u.y = v.y
    · rw [ite_eq_left eq,← eq]
      rw [← eq] at fv
      rw [ih hl.1 _ _ _ fu.1 fv.1,MonoidalLinear.smul_whiskerRight,id_whiskerRight,
        Linear.smul_comp,Category.id_comp,Linear.comp_smul,M.split _ _ _ fu.2,
        val_mul,val_mul,mul_smul (val u.w * val v.w)]
    rw [ite_eq_right eq,M.apart _ _ eq (s.inc _ _ _ ≫ _)]
    simp [val,Z.zero]
end CatLib.MoritaClassification.RankTen.Path.Rows
