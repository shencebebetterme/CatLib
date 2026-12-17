/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Gauge

/-! # Transportation with the orbit parameters left as indeterminates

Transport evaluates to a sum of Laurent monomials. A matrix unit at
the identity vertex gives a genuine morphism, hence comparison along
two right paths to the same vertex yields a Laurent polynomial equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path.Gauge

open CategoryTheory MonoidalCategory MonoidalPreadditive Actions
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- A single signed power of an orbit parameter. -/
abbrev Atom := Color × Color × Label × ℤ

def mon (h : Weights) (u : List Atom) : ℂˣ :=
  (u.map fun a => h a.1 a.2.1 a.2.2.1 ^ a.2.2.2).prod

theorem mon_append (h : Weights) (u v : List Atom) :
    mon h (u ++ v) = mon h u * mon h v := by simp [mon]

def changes (inv : Bool) (r : Color) :
    Shape → Label → Label → Label → Trail → Label → Trail → List Atom
  | .leaf (some c), x,x',y',_,y,_ =>
    let n := exponent c r x x' y y'
    if n = 0 then [] else [(c,r,base c r x,if inv then -n else n)]
  | .pair a b,x,x',y',.node m p q,y,.node n u v =>
    changes inv r b x x' m q n v ++ changes inv r a n m y' p y u
  | _,_,_,_,_,_,_ => []

/-- The parameterized elementary recoupling coefficients. -/
def rule (h : Weights) : Rule where
  value inv r a x x' y' p u :=
    val u.w * ↑(mon h (changes inv r a x x' y' p u.y u.p))
  mul := by
    intro inv r a b x x' y' m p q u v
    simp only [changes,val_mul,mon_append,Units.val_mul]
    ring

abbrev Polynomial := List (Z × List Atom)

def evaluate (h : Weights) (l : Polynomial) : ℂ :=
  pool l fun t => val t.1 * ↑(mon h t.2)

/-- Symbolic transport, retaining a list of powers for each summand. -/
def transport (a b : Shape) (target : Label) (input output : Trail) :
    Route → Label → Trail → Trail → Polynomial
  | [],y,p,q => if y = target ∧ p = input ∧ q = output then [(Z.one,[])] else []
  | (x',r) :: route,y',p,q =>
    let x := endAt route
    (slide false r a x x' y' p).flatMap fun u =>
      (slide true r b x x' y' q).flatMap fun v =>
        if u.y = v.y then
          (transport a b target input output route u.y u.p v.p).map fun t =>
            (Z.mul (Z.mul u.w v.w) t.1,
              changes false r a x x' y' p u.y u.p ++ changes true r b x x' y' q v.y v.p ++ t.2)
        else []

private theorem evaluate_flat {α : Type*} (h : Weights) (l : List α) (f : α → Polynomial) :
    evaluate h (l.flatMap f) = pool l (fun i => evaluate h (f i)) :=
  pool_flat _ _ _

private theorem evaluate_mul (h : Weights) (l : Polynomial) (w z : Z) (p q : List Atom) :
    evaluate h (l.map fun t => (Z.mul (Z.mul w z) t.1,p ++ q ++ t.2)) =
      ((val w * ↑(mon h p)) * (val z * ↑(mon h q))) * evaluate h l := by
  unfold evaluate
  rw [pool_map (fun r : ℂ => ((val w * ↑(mon h p)) * (val z * ↑(mon h q))) * r)
    (mul_zero _) (fun _ _ => mul_add _ _ _)]
  simp only [pool,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [val_mul,mon_append,Units.val_mul]
  ring

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {M : Model C} {a b : Shape} {A B : C} {h : Weights}
    (s : Rows M a A (rule h)) (t : Rows M b B (rule h)) (f : A ⟶ B)

private theorem scalar_pool {α : Type*} (l : List α) (g : α → ℂ) {X Y : C} (j : X ⟶ Y) :
    pool l g • j = pool l (fun i => g i • j) :=
  pool_map (· • j) (zero_smul _ _) (fun _ _ => add_smul _ _ _) _ _

variable {z : Label} {input output : Trail}
    (hs : ok a 0 z input) (ht : ok b 0 z output)
    (rootEq : f ▷ M.V 0 = s.proj 0 z input ≫ t.inc 0 z output)

include hs ht rootEq in
theorem transport_eq (l : Route) (hl : valid l) (y : Label) (p q : Trail)
    (hp : ok a (endAt l) y p) (hq : ok b (endAt l) y q) :
    s.inc (endAt l) y p ≫ f ▷ M.V (endAt l) ≫ t.proj (endAt l) y q =
      evaluate h (transport a b z input output l y p q) • 𝟙 (M.V y) := by
  induction l generalizing y p q with
  | nil =>
    rw [endAt] at hp hq
    rw [endAt,rootEq,← Category.assoc,← Category.assoc,transport]
    by_cases e : y = z
    · subst y
      rw [s.dual _ _ _ _ hp hs,Category.assoc,t.dual _ _ _ _ ht hq]
      by_cases u : p = input <;> by_cases v : q = output <;>
        simp [u,v,show output = q ↔ q = output from eq_comm,evaluate,pool,mon,val,Z.one]
    rw [M.apart _ _ e (s.inc _ _ _ ≫ _)]
    simp [e,evaluate,pool]
  | cons w l ih =>
    obtain ⟨x',r⟩ := w
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hl
    rw [endAt,Rows.expand _ _ _ _ _ _ _ _ _ hl.2 hp hq,transport,evaluate_flat,scalar_pool]
    apply pool_eq
    intro u hu
    rw [evaluate_flat,scalar_pool]
    apply pool_eq
    intro v hv
    have fu := slide_ok _ _ _ _ _ _ _ _ hu
    have fv := slide_ok _ _ _ _ _ _ _ _ hv
    by_cases eq : u.y = v.y
    · rw [ite_eq_left eq,← eq]
      rw [← eq] at fv
      rw [ih hl.1 _ _ _ fu.1 fv.1,MonoidalLinear.smul_whiskerRight,id_whiskerRight,
        Linear.smul_comp,Category.id_comp,Linear.comp_smul,M.split _ _ _ fu.2,
        evaluate_mul]
      simp only [rule,← eq,mul_smul]
    rw [ite_eq_right eq,M.apart _ _ eq (s.inc _ _ _ ≫ _)]
    simp [evaluate,pool]

/-- A pair of paths through which to move a single matrix unit. -/
structure Comparison where
  first : Shape
  second : Shape
  z : Label
  source : Trail
  target : Trail
  left : Route
  right : Route
  y : Label
  p : Trail
  q : Trail

def Comparison.ready (d : Comparison) : Bool :=
  ok d.first 0 d.z d.source && ok d.second 0 d.z d.target &&
    valid d.left && valid d.right && decide (endAt d.left = endAt d.right) &&
    ok d.first (endAt d.left) d.y d.p && ok d.second (endAt d.left) d.y d.q

def Comparison.along (d : Comparison) (r : Route) : Polynomial :=
  transport d.first d.second d.z d.source d.target r d.y d.p d.q

abbrev Weighted (M : Model C) (h : Weights) :=
  ∀ c, Rows M (.leaf (some c)) (M.gen c) (rule h)

section
variable (E : Weighted M h)

private def allRows : (a : Shape) → Σ A : C, Rows M a A (rule h)
  | .leaf (some c) => ⟨_,E c⟩
  | .leaf none =>
    let t := Rows.empty M
    ⟨_,⟨t.inc,t.proj,t.dual,by
      intro r x x' y p g k
      simpa only [standard,rule,changes,mon,List.map_nil,List.prod_nil,Units.val_one,mul_one]
        using t.front r x x' y p g k,by
      intro r x x' y p g k
      simpa only [standard,rule,changes,mon,List.map_nil,List.prod_nil,Units.val_one,mul_one]
        using t.back r x x' y p g k⟩⟩
  | .pair a b => ⟨_,(allRows a).2.join (allRows b).2⟩

include E in
/-- The comparison uses only a matrix unit at the identity vertex.
Neither left word needs to be reduced. -/
theorem compare (d : Comparison) (hd : d.ready) :
    evaluate h (d.along d.left) = evaluate h (d.along d.right) := by
  simp only [Comparison.ready,Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,hl⟩,hr⟩,eq⟩,p⟩,q⟩ := hd
  obtain ⟨A,s⟩ := allRows E d.first
  obtain ⟨B,t⟩ := allRows E d.second
  let g := s.proj 0 d.z d.source ≫ t.inc 0 d.z d.target
  let f := (rho M A).inv ≫ g ≫ (rho M B).hom
  have e : f ▷ M.V 0 = s.proj 0 d.z d.source ≫ t.inc 0 d.z d.target := by
    apply (cancel_mono (rho M B).hom).mp
    rw [Rows.norm_proj]
    simp [f,g]
  have l := transport_eq s t f h₁ h₂ e _ hl _ _ _ p q
  rw [eq] at p q
  have r := transport_eq s t f h₁ h₂ e _ hr _ _ _ p q
  rw [eq] at l
  let := M.simple d.y
  exact smul_left_injective ℂ (id_nonzero _) (l.symm.trans r)

include E in
theorem mon_compare (d : Comparison) (h₀ : d.ready) (u v : List Atom)
    (l : d.along d.left = [(Z.one,u)]) (r : d.along d.right = [(Z.one,v)]) :
    mon h u = mon h v := by
  have e := compare E d h₀
  rw [l,r] at e
  apply Units.ext
  simpa [evaluate,pool,val,Z.one] using e
end

end CatLib.MoritaClassification.RankTen.Path.Gauge
