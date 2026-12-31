import Mathlib.Data.Int.GCD
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/- Rectangle counts. The statement uses unordered finite sets and diagonals.
   A code uses signed sides in a primitive lattice direction and its left normal.
   No convexity, diameter bound or lattice boundary convention is needed here. -/
namespace LatticeRect
open Finset

abbrev Pt := ℤ × ℤ
structure Frame where
  a : Pt
  b : Pt
  c : Pt
  d : Pt

def Frame.pts (q : Frame) : Finset Pt := {q.a, q.b, q.c, q.d}

def distSq (p q : Pt) : ℤ := (p.1 - q.1)^2 + (p.2 - q.2)^2

def Separate (q : Frame) : Prop :=
  q.a ≠ q.b ∧ q.a ≠ q.c ∧ q.a ≠ q.d ∧ q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d

def Diag (q : Frame) : Prop :=
  Separate q ∧ q.a.1 + q.d.1 = q.b.1 + q.c.1 ∧ q.a.2 + q.d.2 = q.b.2 + q.c.2 ∧
  distSq q.a q.d = distSq q.b q.c

def IsRect (s : Finset Pt) : Prop := ∃ q : Frame, Diag q ∧ q.pts = s

structure Code where
  x : Pt
  u : Pt
  k : ℤ
  l : ℤ

def Legal (p : Code) : Prop := Int.gcd p.u.1 p.u.2 = 1 ∧ p.k ≠ 0 ∧ p.l ≠ 0

def Code.frame (p : Code) : Frame :=
  let (x,y) := p.x
  let (a,b) := p.u
  ⟨(x,y), (x+p.k*a, y+p.k*b), (x-p.l*b, y+p.l*a),
    (x+p.k*a-p.l*b, y+p.k*b+p.l*a)⟩

abbrev Reps (s : Finset Pt) := {p : Code // Legal p ∧ p.frame.pts = s}
abbrev Bits := Bool × Bool × Bool × Bool
abbrev Shapes (P : Finset Pt) := {s : Finset Pt // s ⊆ P ∧ IsRect s}
abbrev AllCodes (P : Finset Pt) := {p : Code // Legal p ∧ p.frame.pts ⊆ P}

def CountClaim : Prop :=
  (∀ s, (IsRect s ↔ Nonempty (Reps s)) ∧ (IsRect s → Nonempty (Bits ≃ Reps s))) ∧
  ∀ P, Finite (Shapes P) ∧ Finite (AllCodes P) ∧
    (∀ [Fintype (Shapes P)] [Fintype (AllCodes P)],
      Fintype.card (AllCodes P) = 16 * Fintype.card (Shapes P))

/-- Q is a positive definite, determinant-one symmetric matrix.
    Its ellipse and its quarter turn meet inside the unit disk. -/
def EllipseClaim : Prop :=
  ∀ a b c x y : ℝ, 0 < a → a*c - b^2 = 1 →
    a*x^2 + 2*b*x*y + c*y^2 ≤ 1 →
    a*y^2 - 2*b*x*y + c*x^2 ≤ 1 →
    x^2 + y^2 ≤ 1

/-- One shell estimate used in the bounded-diameter analysis.
    a and b are the radial bounds for two orthogonal sides. -/
def SideClaim : Prop :=
  ∀ L w a b s c : ℝ, 0 < w → w ≤ L → 0 ≤ a → 0 ≤ b → 0 ≤ s → 0 ≤ c →
  s^2 + c^2 = 1 → s ≤ c → a ≤ L → a*s ≤ w → b*c ≤ w →
  a*b*(w+L*s) ≤ 4*L*w^2


theorem ellipse_checked : EllipseClaim := by
  intro a b c x y ha hdet h₁ h₂
  have ht : 2 ≤ a+c := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith [sq_nonneg (a-1), sq_nonneg b]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg (sq_nonneg x) (sq_nonneg y))]

theorem sides_checked : SideClaim := by
  intro L w a b s c hw hwL ha hb hs hc hid hsc haL has hbc
  have hL : 0 < L := lt_of_lt_of_le hw hwL
  have hc' : 1 ≤ 2*c := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr hsc) (add_nonneg hc hs),
      mul_pos (sub_pos.mpr h) (show 0 < 1+2*c by linarith)]
  have hb' : b ≤ 2*w := by nlinarith [mul_le_mul_of_nonneg_left hc' hb]
  have haa : a*(w+L*s) ≤ 2*L*w := by
    nlinarith [mul_le_mul_of_nonneg_left has hL.le, mul_le_mul_of_nonneg_right haL hw.le]
  calc
    _ = b*(a*(w+L*s)) := by ring
    _ ≤ (2*w)*(2*L*w) := mul_le_mul hb' haa
      (mul_nonneg ha (add_nonneg hw.le (mul_nonneg hL.le hs))) (by linarith)
    _ = _ := by ring

/-- In a parallelogram, equal diagonals are equivalent to a right angle. -/
theorem angle_iff (q : Frame)
    (h : q.a.1 + q.d.1 = q.b.1 + q.c.1) (h' : q.a.2 + q.d.2 = q.b.2 + q.c.2) :
    distSq q.a q.d = distSq q.b q.c ↔
    (q.b.1-q.a.1)*(q.c.1-q.a.1) + (q.b.2-q.a.2)*(q.c.2-q.a.2) = 0 := by
  unfold distSq
  rw [show q.d.1 = q.b.1 + q.c.1 - q.a.1 by linarith,
      show q.d.2 = q.b.2 + q.c.2 - q.a.2 by linarith]
  constructor <;> intro he <;> linarith

private theorem nonzero {a b : ℤ} (h : Int.gcd a b = 1) : a ≠ 0 ∨ b ≠ 0 :=
  Int.ne_zero_of_gcd (by omega : Int.gcd a b ≠ 0)

theorem fromCode (p : Code) (h : Legal p) : Diag p.frame := by
  rcases p with ⟨⟨x,y⟩,⟨a,b⟩,k,l⟩
  change Int.gcd a b = 1 ∧ k ≠ 0 ∧ l ≠ 0 at h
  obtain ⟨hg,hk,hl⟩ := h
  have hpos : 0 < a^2+b^2 := by
    rcases nonzero hg with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero h)
  have hdist : 0 < (k^2+l^2)*(a^2+b^2) :=
    mul_pos (add_pos (sq_pos_of_ne_zero hk) (sq_pos_of_ne_zero hl)) hpos
  have hsep₁ : k*a ≠ 0 ∨ k*b ≠ 0 :=
    (nonzero hg).imp (mul_ne_zero hk) (mul_ne_zero hk)
  have hsep₂ : l*a ≠ 0 ∨ l*b ≠ 0 :=
    (nonzero hg).imp (mul_ne_zero hl) (mul_ne_zero hl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Separate, Code.frame, ne_eq, Prod.mk.injEq]
    refine ⟨by omega, by omega, ?_, ?_, by omega, by omega⟩
    · rintro ⟨hm,hn⟩
      have h₁ : k*a-l*b = 0 := by linarith
      have h₂ : k*b+l*a = 0 := by linarith
      have hz : (k^2+l^2)*(a^2+b^2) = (k*a-l*b)^2+(k*b+l*a)^2 := by ring
      rw [h₁,h₂] at hz
      linarith only [hdist,hz]
    · rintro ⟨hm,hn⟩
      have h₁ : k*a+l*b = 0 := by linarith
      have h₂ : k*b-l*a = 0 := by linarith
      have hz : (k^2+l^2)*(a^2+b^2) = (k*a+l*b)^2+(k*b-l*a)^2 := by ring
      rw [h₁,h₂] at hz
      linarith only [hdist,hz]
  all_goals simp only [Code.frame, distSq]; ring

/-- Every integral perpendicular to a primitive vector is an integral
    multiple of its left normal. The multiplier is unique. -/
theorem normal {a b x y : ℤ} (h : Int.gcd a b = 1) (hp : a*x + b*y = 0) :
    ∃! l : ℤ, x = -l*b ∧ y = l*a := by
  let s := Int.gcdA a b
  let t := Int.gcdB a b
  have he : a*s+b*t = 1 := by
    rw [← Int.gcd_eq_gcd_ab, h]
    rfl
  refine ⟨s*y-t*x, ⟨?_,?_⟩, ?_⟩
  · linarith [congrArg (fun u => u*x) he, congrArg (fun u => u*s) hp]
  · linarith [congrArg (fun u => u*y) he, congrArg (fun u => u*t) hp]
  · rintro l ⟨hx,hy⟩
    rw [hx,hy]
    linarith [congrArg (fun u => u*l) he]

private theorem ofFrame (q : Frame) (h : Diag q) :
    ∃ p : Code, Legal p ∧ p.frame = q ∧ 0 < p.k := by
  rcases q with ⟨⟨x,y⟩,⟨x₁,y₁⟩,⟨x₂,y₂⟩,⟨x₃,y₃⟩⟩
  obtain ⟨hsep,hx,hy,hd⟩ := h
  have hp := (angle_iff _ hx hy).mp hd
  simp only [Separate, ne_eq, Prod.mk.injEq] at hsep
  change x+x₃ = x₁+x₂ at hx
  change y+y₃ = y₁+y₂ at hy
  change (x₁-x)*(x₂-x) + (y₁-y)*(y₂-y) = 0 at hp
  have hpos : 0 < Int.gcd (x₁-x) (y₁-y) := by
    apply Nat.pos_of_ne_zero
    rw [ne_eq, Int.gcd_eq_zero_iff]
    omega
  obtain ⟨k,a,b,hk,hg,ha,hb⟩ := Int.exists_gcd_one' hpos
  have hk' : 0 < (k : ℤ) := by omega
  have hperp : a*(x₂-x)+b*(y₂-y) = 0 := by
    rw [ha,hb] at hp
    apply mul_left_cancel₀ hk'.ne'
    linarith
  obtain ⟨l,⟨hl₁,hl₂⟩,_⟩ := normal hg hperp
  have hl : l ≠ 0 := by
    intro h0
    rw [h0] at hl₁ hl₂
    simp at hl₁ hl₂
    omega
  refine ⟨⟨(x,y),(a,b),k,l⟩, ⟨hg,hk'.ne',hl⟩, ?_, hk'⟩
  simp only [Code.frame, Frame.mk.injEq, Prod.mk.injEq]
  refine ⟨True.intro, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩ <;> linarith


private theorem signedFrame (q : Frame) (hq : Diag q) (s : Bool) :
    ∃ p : Code, Legal p ∧ p.frame = q ∧ decide (0 < p.k) = s := by
  obtain ⟨⟨⟨x,y⟩,⟨a,b⟩,k,l⟩,⟨hg,hk,hl⟩,rfl,hpos⟩ := ofFrame q hq
  change 0 < k at hpos
  cases s
  · refine ⟨⟨(x,y),(-a,-b),-k,-l⟩, ?_, ?_, ?_⟩
    · change Int.gcd a b = 1 at hg
      change k ≠ 0 at hk
      change l ≠ 0 at hl
      simp [Legal, hg, hk, hl]
    · simp [Code.frame]
    · simp [hpos.le]
  · exact ⟨⟨(x,y),(a,b),k,l⟩, ⟨hg,hk,hl⟩, rfl, decide_eq_true hpos⟩

private theorem codeUnique {p r : Code} (hp : Legal p) (hr : Legal r)
    (he : p.frame = r.frame) (hs : decide (0 < p.k) = decide (0 < r.k)) : p = r := by
  rcases p with ⟨⟨x,y⟩,⟨a,b⟩,k,l⟩
  rcases r with ⟨⟨u,v⟩,⟨c,d⟩,m,n⟩
  simp only [Legal] at hp hr
  simp only [Code.frame, Frame.mk.injEq, Prod.mk.injEq] at he
  obtain ⟨⟨rfl,rfl⟩, ⟨h₁,h₂⟩, ⟨h₃,h₄⟩,_⟩ := he
  have h₅ : k*a = m*c := by linarith
  have h₆ : k*b = m*d := by linarith
  have habs : k.natAbs = m.natAbs := by
    have hi : Int.gcd (k*a) (k*b) = Int.gcd (m*c) (m*d) := by rw [h₅,h₆]
    simpa only [Int.gcd_mul_left,hp.1,hr.1,mul_one] using hi
  change decide (0 < k) = decide (0 < m) at hs
  have hkm : k = m := by
    have hiff : 0 < k ↔ 0 < m := by simpa using hs
    omega
  subst m
  have hac := mul_left_cancel₀ hp.2.1 h₅
  have hbd := mul_left_cancel₀ hp.2.1 h₆
  subst c d
  have hln : l = n := by
    rcases nonzero hp.1 with ha | hb
    · exact mul_right_cancel₀ ha (show l*a = n*a by linarith)
    · exact mul_right_cancel₀ hb (show l*b = n*b by linarith)
  subst n
  rfl

private def move (q : Frame) : Bool × Bool → Frame
  | (false,false) => q
  | (false,true)  => ⟨q.b,q.a,q.d,q.c⟩
  | (true,false)  => ⟨q.c,q.d,q.a,q.b⟩
  | (true,true)   => ⟨q.d,q.c,q.b,q.a⟩

private def swap (q : Frame) (b : Bool) : Frame :=
  if b then ⟨q.a,q.c,q.b,q.d⟩ else q

private theorem distSymm (a b : Pt) : distSq a b = distSq b a := by unfold distSq; ring

private theorem moves {q : Frame} (h : Diag q) (i : Bool × Bool) :
    Diag (move q i) ∧ (move q i).pts = q.pts := by
  obtain ⟨hs,hx,hy,hd⟩ := h
  have hda := distSymm q.d q.a
  have hcb := distSymm q.c q.b
  unfold Separate at hs
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;> simp only [move,Diag,Separate,Frame.pts] <;>
    constructor
  all_goals first | (ext z; simp only [mem_insert,mem_singleton]; tauto) | grind

private theorem swaps {q : Frame} (h : Diag q) (i : Bool) :
    Diag (swap q i) ∧ (swap q i).pts = q.pts := by
  obtain ⟨hs,hx,hy,hd⟩ := h
  have hcb := distSymm q.c q.b
  unfold Separate at hs
  cases i <;> simp only [swap, Bool.false_eq_true, ↓reduceIte, Diag, Separate, Frame.pts] <;>
    constructor
  all_goals first | (ext z; simp only [mem_insert,mem_singleton]; tauto) | grind

private theorem locate {q : Frame} (h : Diag q) {z : Pt} (hz : z ∈ q.pts) :
    ∃! i : Bool × Bool, (move q i).a = z := by
  have hs := h.1
  unfold Separate at hs
  simp only [Frame.pts, mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  case inl => refine ⟨(false,false),rfl,?_⟩; rintro ⟨i,j⟩; cases i <;> cases j <;> simp only [move] <;> grind
  case inr.inl => refine ⟨(false,true),rfl,?_⟩; rintro ⟨i,j⟩; cases i <;> cases j <;> simp only [move] <;> grind
  case inr.inr.inl => refine ⟨(true,false),rfl,?_⟩; rintro ⟨i,j⟩; cases i <;> cases j <;> simp only [move] <;> grind
  refine ⟨(true,true),rfl,?_⟩
  all_goals
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp only [move] <;> grind

private theorem mid {q : Frame} (h : Diag q) (f : Pt → ℤ) (hf : f q.a + f q.d = f q.b + f q.c) :
    ∑ z ∈ q.pts, f z = 2 * (f q.a + f q.d) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.1
  simp [Frame.pts, h₁,h₂,h₃,h₄,h₅,h₆]
  linarith

private theorem sameStart {p q : Frame} (hp : Diag p) (hq : Diag q)
    (hs : p.pts = q.pts) (ha : p.a = q.a) : ∃! i, swap p i = q := by
  have hx := mid hp Prod.fst hp.2.1
  have hy := mid hp Prod.snd hp.2.2.1
  rw [hs,mid hq Prod.fst hq.2.1,ha] at hx
  rw [hs,mid hq Prod.snd hq.2.2.1,ha] at hy
  have hd : p.d = q.d := Prod.ext (by linarith) (by linarith)
  have h₁ : p.b ∈ q.pts := hs ▸ (show p.b ∈ p.pts by simp [Frame.pts])
  have h₂ : p.c ∈ q.pts := hs ▸ (show p.c ∈ p.pts by simp [Frame.pts])
  simp only [Frame.pts,mem_insert,mem_singleton] at h₁ h₂
  have sep := hp.1
  unfold Separate at sep
  have hor : (p.b = q.b ∧ p.c = q.c) ∨ (p.b = q.c ∧ p.c = q.b) := by grind
  cases p; cases q
  rcases hor with hor | hor
  all_goals first | (refine ⟨false, ?_, ?_⟩; · simp only [swap, Bool.false_eq_true, ↓reduceIte, Frame.mk.injEq]; grind) | refine ⟨true, ?_, ?_⟩
  all_goals
    try intro i; cases i
    all_goals simp only [swap, Bool.false_eq_true, ↓reduceIte, Frame.mk.injEq]; grind


abbrev Labels (s : Finset Pt) := {q : Frame // Diag q ∧ q.pts = s}

theorem labelings {s : Finset Pt} (h : IsRect s) :
    Nonempty ((Bool × Bool × Bool) ≃ Labels s) := by
  obtain ⟨q,hq,rfl⟩ := h
  let f : (Bool × Bool × Bool) → Labels q.pts := fun ⟨i,j,k⟩ =>
    ⟨swap (move q (i,j)) k, (swaps (moves hq (i,j)).1 k).1,
      (swaps (moves hq (i,j)).1 k).2.trans (moves hq (i,j)).2⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
    have hs : swap (move q (i,j)) k = swap (move q (i',j')) k' := congrArg Subtype.val he
    have ha : (move q (i,j)).a = (move q (i',j')).a := by
      have hx := congrArg Frame.a hs
      cases k <;> cases k' <;> exact hx
    have hm : (move q (i',j')).a ∈ q.pts := by
      rw [← (moves hq (i',j')).2]
      simp [Frame.pts]
    have hij := (locate hq hm).unique ha (show (move q (i',j')).a = _ from rfl)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hij
    have hgood := (moves hq (i,j)).1
    have huu := sameStart hgood (swaps hgood k').1 (swaps hgood k').2.symm
      (by cases k' <;> rfl)
    have : k = k' := huu.unique hs rfl
    rw [this]
  · rintro ⟨r,hr,hset⟩
    have hm : r.a ∈ q.pts := by rw [← hset]; simp [Frame.pts]
    obtain ⟨⟨i,j⟩,ha,_⟩ := locate hq hm
    obtain ⟨k,hk,_⟩ := sameStart (moves hq (i,j)).1 hr ((moves hq (i,j)).2.trans hset.symm) ha
    exact ⟨(i,j,k),Subtype.ext hk⟩

theorem sixteen {s : Finset Pt} (h : IsRect s) : Nonempty (Bits ≃ Reps s) := by
  obtain ⟨e⟩ := labelings h
  let f : Reps s → Bits := fun p =>
    (decide (0 < p.val.k), e.symm ⟨p.val.frame, fromCode p.val p.property.1,p.property.2⟩)
  refine ⟨(Equiv.ofBijective f ⟨?_,?_⟩).symm⟩
  · intro p r he
    have hh := Prod.mk.inj he
    exact Subtype.ext (codeUnique p.property.1 r.property.1
      (congrArg Subtype.val (e.symm.injective hh.2)) hh.1)
  · rintro ⟨i,j⟩
    obtain ⟨p,hp,hf,hi⟩ := signedFrame (e j).val (e j).property.1 i
    refine ⟨⟨p,hp, congrArg Frame.pts hf |>.trans (e j).property.2⟩, Prod.ext hi ?_⟩
    exact (e.symm_apply_eq).mpr (Subtype.ext hf)

theorem counted (P : Finset Pt) :
    Nonempty (AllCodes P ≃ (Bits × Shapes P)) := by
  classical
  let e : (s : Shapes P) → (Bits ≃ Reps s.val) := fun s => (sixteen s.property.2).some
  let g : Bits × Shapes P → AllCodes P := fun ⟨b,s⟩ =>
    let p := e s b
    ⟨p.val,p.property.1, by rw [p.property.2]; exact s.property.1⟩
  have img (b : Bits) (s : Shapes P) : (g (b,s)).val.frame.pts = s.val :=
    (e s b).property.2
  refine ⟨(Equiv.ofBijective g ⟨?_,?_⟩).symm⟩
  · rintro ⟨b,s⟩ ⟨c,t⟩ he
    have hst : s = t := Subtype.ext (by rw [← img b s, ← img c t, he])
    subst t
    have : b = c := (e s).injective (Subtype.ext (congrArg (fun z : AllCodes P => z.val) he))
    rw [this]
  · rintro ⟨p,hp,hs⟩
    let s : Shapes P := ⟨p.frame.pts, hs, p.frame, fromCode p hp, rfl⟩
    let r : Reps s.val := ⟨p,hp,rfl⟩
    exact ⟨((e s).symm r,s), Subtype.ext (congrArg (fun z : Reps s.val => z.val) ((e s).apply_symm_apply r))⟩

theorem count_checked : CountClaim := by
  classical
  constructor
  · intro s
    refine ⟨⟨fun h => ?_, ?_⟩, sixteen⟩
    · exact ⟨(sixteen h).some (false,false,false,false)⟩
    · rintro ⟨⟨p,hp,hs⟩⟩
      exact ⟨p.frame,fromCode p hp,hs⟩
  intro P
  let frame (s : Shapes P) := Classical.choose s.property.2
  have hs (s : Shapes P) : (frame s).pts = s.val := (Classical.choose_spec s.property.2).2
  have hsub (s : Shapes P) : (frame s).pts ⊆ P := by rw [hs]; exact s.property.1
  let f : Shapes P → (↥P × ↥P × ↥P × ↥P) := fun s =>
    (⟨(frame s).a,hsub s (by simp [Frame.pts])⟩,⟨(frame s).b,hsub s (by simp [Frame.pts])⟩,
     ⟨(frame s).c,hsub s (by simp [Frame.pts])⟩,⟨(frame s).d,hsub s (by simp [Frame.pts])⟩)
  have hf : Function.Injective f := by
    intro s t he
    simp only [f,Prod.mk.injEq,Subtype.mk.injEq] at he
    apply Subtype.ext
    rw [← hs s, ← hs t]
    simp only [Frame.pts,he.1,he.2.1,he.2.2.1,he.2.2.2]
  let _ := Fintype.ofInjective f hf
  obtain ⟨e⟩ := counted P
  let _ := Fintype.ofInjective e e.injective
  refine ⟨inferInstance,inferInstance,?_⟩
  intro a b
  rw [Fintype.card_congr e, Fintype.card_prod]
  have hbits : Fintype.card Bits = 16 := by simp [Bits, Fintype.card_prod]
  rw [hbits]

#print axioms count_checked
#print axioms ellipse_checked
#print axioms sides_checked
end LatticeRect


namespace LatticeRect
open Finset

/-- The interval section for strict admissibility. Both coordinates of
    the rotation are strictly positive. The other forms follow by symmetry. -/
theorem section_exact {c s x : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2 = 1)
    (hxc : c ≤ x) (hxs : s ≤ x) (hx : x ≤ 1) :
    ((∀ y : ℝ, (-1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ c*x+s*y ∧ c*x+s*y ≤ 1 ∧
        -1 ≤ -s*x+c*y ∧ -s*x+c*y ≤ 1) ↔
       ((s*x-1)/c ≤ y ∧ y ≤ (1-c*x)/s))) ∧
    (s*x-1)/c < (1-c*x)/s ∧ -(c/s+s/c) < 0 := by
  have hc1 : c < 1 := by nlinarith [sq_pos_of_ne_zero hs.ne']
  have hs1 : s < 1 := by nlinarith [sq_pos_of_ne_zero hc.ne']
  have hxp := hc.trans_le hxc
  have hxc' := mul_le_mul_of_nonneg_left hxc hc.le
  have hxs' := mul_le_mul_of_nonneg_left hxs hs.le
  have hcx : c*x < 1 := by nlinarith [mul_le_mul_of_nonneg_left hx hc.le]
  have hsx : s*x < 1 := by nlinarith [mul_le_mul_of_nonneg_left hx hs.le]
  refine ⟨?_,lt_trans (div_neg_of_neg_of_pos (sub_neg.mpr hsx) hc)
    (div_pos (sub_pos.mpr hcx) hs), neg_neg_of_pos (add_pos (div_pos hc hs) (div_pos hs hc))⟩
  intro y
  rw [div_le_iff₀ hc,le_div_iff₀ hs]
  constructor
  · rintro ⟨_,_,_,h₁,h₂,_⟩
    constructor <;> linarith
  rintro ⟨h₁,h₂⟩
  have hy : -1 ≤ y := by
    apply le_of_mul_le_mul_left _ hc
    nlinarith
  have hy' : y ≤ 1 := by
    apply le_of_mul_le_mul_left _ hs
    nlinarith
  exact ⟨hy,hy', by nlinarith [mul_le_mul_of_nonneg_left hy hs.le, mul_pos hc hxp],
    by linarith, by linarith, by nlinarith [mul_le_mul_of_nonneg_left hy' hc.le, mul_pos hs hxp]⟩

private theorem sum_le_sum {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ i ∈ range n, f i ≤ g i) :
    (∑ i ∈ range n, f i) ≤ ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact add_le_add (ih fun i hi => h i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))))
      (h n (mem_range.mpr (Nat.lt_succ_self n)))

private theorem sum_nonneg {n : ℕ} {f : ℕ → ℝ}
    (h : ∀ i ∈ range n, 0 ≤ f i) : 0 ≤ ∑ i ∈ range n, f i := by
  have h' := sum_le_sum (f := fun _ => 0) (g := f) (n := n) h
  simpa using h'

private theorem telescope (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range n, (f i - f (i+1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- Averages in unit cells b and their two diagonal samples f.
    This is the complete finite quadrature comparison, including the two axes. -/
theorem grid_bracket (m n : ℕ) (f b : ℕ → ℕ → ℝ)
    (h0 : ∀ i j, 0 ≤ f i j)
    (hb : ∀ i < m, ∀ j < n, f (i+1) (j+1) ≤ b i j ∧ b i j ≤ f i j) :
    let gap := ∑ i ∈ range m, ∑ j ∈ range n, (b i j - f (i+1) (j+1))
    0 ≤ gap ∧ gap ≤ (∑ j ∈ range n, f 0 j) + (∑ i ∈ range m, f (i+1) 0) := by
  dsimp
  constructor
  · exact sum_nonneg fun i hi => sum_nonneg fun j hj =>
      sub_nonneg.mpr (hb i (mem_range.mp hi) j (mem_range.mp hj)).1
  have hrow (i : ℕ) (hi : i ∈ range m) :
      (∑ j ∈ range n, (b i j - f (i+1) (j+1))) ≤
      ((∑ j ∈ range n, f i j) - ∑ j ∈ range n, f (i+1) j) + f (i+1) 0 := by
    calc
      _ ≤ ∑ j ∈ range n, ((f i j - f (i+1) j) + (f (i+1) j - f (i+1) (j+1))) := by
        refine sum_le_sum fun j hj => ?_
        linarith [(hb i (mem_range.mp hi) j (mem_range.mp hj)).2]
      _ ≤ _ := by
        rw [sum_add_distrib, telescope n (f (i+1)), sum_sub_distrib]
        linarith [h0 (i+1) n]
  apply (sum_le_sum hrow).trans
  rw [sum_add_distrib, telescope m (fun i => ∑ j ∈ range n, f i j)]
  have hlast : 0 ≤ ∑ j ∈ range n, f m j := sum_nonneg fun j _ => h0 m j
  linarith

/-- Equal area A. The three intersections are E with its translated
    quarter turn, with its centered quarter turn, and with the disk.
    The first and last inequalities are triangle bounds for symmetric difference. -/
theorem orbit_bridge {A shifted centered disk η α : ℝ}
    (hpair : 2*(A-shifted) ≤ η+η) (hmax : shifted ≤ centered)
    (hinc : centered ≤ disk) (htri : α ≤ η+2*(A-disk)) : α ≤ 3*η := by
  linarith

/-- Conditional finite bound. R is the count divided by N^2, H is log N,
    S is the weighted direction sum after the same area normalization.
    U is the angular coefficient before division by sixteen. -/
theorem stability_transfer {R S U H top c α e₁ e₂ e₃ disk : ℝ}
    (hH : 0 ≤ H)
    (hcount : 16*R ≤ S+e₁)
    (hsum : S ≤ U*H+e₂)
    (hshape : U ≤ 16*top-c*α^2)
    (hlower : top*H-e₃ ≤ disk) :
    16*R + c*α^2*H ≤ 16*top*H + e₁ + e₂ ∧
    c*α^2*H ≤ 16*(disk-R+e₃) + e₁ + e₂ := by
  have ha := mul_le_mul_of_nonneg_right hshape hH
  constructor <;> linarith

/-- If a corner in the coordinate box has escaped a radially perturbed
    disk, one coordinate lies in an opposite-end strip. -/
theorem escape_strip {x y u v η : ℝ}
    (hu : u ≤ x) (hv : v ≤ y)
    (hloss : x^2-u^2+y^2-v^2 < η*((x-u)+(y-v))) :
    x+u < η ∨ y+v < η := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h.1),
    mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h.2)]

/-- Signed squared-radius length of the deleted part of a horizontal slice. -/
theorem slice_length {x u y lo hi : ℝ} (hx : 0 < x) (hu : 0 ≤ u)
    (ha : (x^2+y^2-1)/2 = hi) (hb : (u^2+y^2-1)/2 = lo) :
    x-u = 2*(hi-lo)/(x+u) := by
  rw [eq_div_iff (add_pos_of_pos_of_nonneg hx hu).ne']
  linarith

theorem mode_gap {q : ℝ} (hq : 0 < q) (h x : ℝ) :
    h^2/(4*q) - (h*x-q*x^2) = q*(x-h/(2*q))^2 := by
  field_simp
  ring

#print axioms section_exact
#print axioms grid_bracket
#print axioms orbit_bridge
#print axioms stability_transfer
#print axioms escape_strip
#print axioms slice_length
#print axioms mode_gap
end LatticeRect


namespace LatticeRect
open Finset

/-- Real coordinates of the diagonal change of variables. X=(x,y),
    Y=(u,v), so that the second vertex is iY=(-v,u). The remaining
    vertices computed by a doubled rotation agree with the two real forms. -/
theorem diagonal_rotation {c s : ℝ} (h : c^2+s^2 = 1) (x y u v : ℝ) :
    let z₁ := (x-v)/2
    let z₂ := (y+u)/2
    let w₁ := (x+v)/2
    let w₂ := (y-u)/2
    let d := c^2-s^2
    let t := 2*c*s
    z₁ + d*w₁ - t*w₂ = c*(c*x+s*u) - s*(c*y+s*v) ∧
    z₂ + t*w₁ + d*w₂ = s*(c*x+s*u) + c*(c*y+s*v) ∧
    z₁ - d*w₁ + t*w₂ = -(s*(-s*x+c*u) + c*(-s*y+c*v)) ∧
    z₂ - t*w₁ - d*w₂ = c*(-s*x+c*u) - s*(-s*y+c*v) := by
  dsimp
  have h₁ : (c^2+s^2)*(x-v) = x-v := by rw [h, one_mul]
  have h₂ : (c^2+s^2)*(y+u) = y+u := by rw [h, one_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂]

/-- The radial identity gives a relative error bound even when the missing
    length is arbitrarily small. hangle bounds the error of the radial
    perturbation between the reflected endpoint and the boundary point. -/
theorem reflected_gap {x l y rad ref η : ℝ} (hl : 0 ≤ l) (hsmall : l ≤ 2*η)
    (hr : ((x-l)^2+y^2-1)/2 = rad) (hangle : |rad-ref| ≤ η*l) :
    (x-2*η)*l ≤ (x^2+y^2-1)/2-ref ∧
    (x^2+y^2-1)/2-ref ≤ (x+2*η)*l := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hangle
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hsmall hl]

/-- Each finite mode truncation gives a quantitative distance estimate. -/
theorem spectral_gap (n : ℕ) (κ : ℝ) (hk : 0 < κ) (q h x : ℕ → ℝ)
    (hl : ∀ i < n, κ ≤ q i) :
    κ * (∑ i ∈ range n, (x i - h i/(2*q i))^2) ≤
      (∑ i ∈ range n, h i^2/(4*q i)) -
      ∑ i ∈ range n, (h i*x i - q i*x i^2) := by
  rw [← sum_sub_distrib]
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := hl n (Nat.lt_succ_self n)
    have hprev := ih (fun i hi => hl i (Nat.lt_succ_of_lt hi))
    rw [sum_range_succ,sum_range_succ,mul_add,mode_gap (hk.trans_le hn)]
    exact add_le_add hprev (mul_le_mul_of_nonneg_right hn (sq_nonneg _))

/-- A one-dimensional Gaussian moment bound suffices for strict positivity
    of the fourth harmonic theta sum at every t at least one. -/
theorem theta_positive {a b c : ℝ} (ha : 1 ≤ a) (hb : 0 < b)
    (hu : b < 1/3) (hc : b ≤ c) : 0 < 2*c*a-6*b^2 := by
  nlinarith [mul_le_mul_of_nonneg_left ha (hb.le.trans hc),
    mul_lt_mul_of_pos_left hu hb]

/-- Given positive theta coefficient B and p (the circle constant), the
    single fourth harmonic has a negative optimum and a positive gain. -/
theorem fourth_mode {p B : ℝ} (hp : 0 < p) (hB : 0 < B) (x : ℝ) :
    let h := -32*B/(3*p)
    let q : ℝ := 160/3
    let a := -B/(10*p)
    a < 0 ∧ 0 < 8*B^2/(15*p) ∧
      p*(h*x-q*x^2) = 8*B^2/(15*p) - p*q*(x-a)^2 := by
  dsimp
  refine ⟨div_neg_of_neg_of_pos (neg_neg_of_pos hB) (mul_pos (by norm_num) hp),
    div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hB.ne')) (mul_pos (by norm_num) hp), ?_⟩
  field_simp
  ring

/-- Pairing antipodal angles cancels the first-order translation. -/
theorem opposite_pair (g shift : ℝ) : 2*|g| ≤ |g-shift| + |g+shift| := by
  have h := abs_add_le (g-shift) (g+shift)
  rw [show g-shift+(g+shift) = 2*g by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact h

/-- The preliminary size control at the logarithmic scale. The inequalities
    compare a normalized candidate with the disk. c is the quadratic loss
    constant, L the first-order Lipschitz bound, and e/H the tolerance. -/
theorem scale_bound {H m c L e deficit gain : ℝ}
    (hH : 0 < H) (hc : 0 < c) (hD : c*m^2 ≤ deficit) (hL : gain ≤ L*m)
    (hnear : H*deficit ≤ gain+e/H) :
    (c*(H*m))^2 ≤ L^2 + 2*c*e := by
  have h₁ := mul_le_mul_of_nonneg_left hD hH.le
  have h₂ : H*(H*(c*m^2)) ≤ H*(L*m+e/H) :=
    mul_le_mul_of_nonneg_left (by linarith) hH.le
  rw [mul_add, mul_div_cancel₀ _ hH.ne'] at h₂
  nlinarith only [mul_le_mul_of_nonneg_left h₂ hc.le, sq_nonneg (c*(H*m)-L)]

#print axioms diagonal_rotation
#print axioms reflected_gap
#print axioms spectral_gap
#print axioms theta_positive
#print axioms fourth_mode
#print axioms opposite_pair
#print axioms scale_bound
end LatticeRect


namespace LatticeRect
open Finset

/-- Projection on a specified direction. A unit direction is supplied in the theorems. -/
def project (a b : ℝ) (z : Pt) : ℝ := a*z.1 + b*z.2

def InBand (P : Finset Pt) (a b t w : ℝ) : Prop :=
  ∀ z ∈ P, t ≤ project a b z ∧ project a b z ≤ t+w

private theorem unit_sq {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ (k:ℝ)^2 := by
  have hp : (0 : ℤ) < k^2 := sq_pos_of_ne_zero hk
  have he : (1 : ℤ) ≤ k^2 := by omega
  exact_mod_cast he

private theorem proj_sq {a b t w : ℝ} {P : Finset Pt} (hb : InBand P a b t w)
    {x y : Pt} (hx : x ∈ P) (hy : y ∈ P) :
    (project a b x - project a b y)^2 ≤ w^2 := by
  obtain ⟨xl,xu⟩ := hb x hx
  obtain ⟨yl,yu⟩ := hb y hy
  have hp : 0 ≤ w + (project a b x - project a b y) := by linarith
  have hm : 0 ≤ w - (project a b x - project a b y) := by linarith
  nlinarith only [mul_nonneg hp hm]

/-- The diagonal projections control the primitive direction in *any* strip. -/
theorem primitive_band (p : Code) (hp : Legal p) {a b t w : ℝ} (hn : a^2+b^2=1)
    (hb : InBand p.frame.pts a b t w) :
    1 ≤ (p.u.1:ℝ)^2+(p.u.2:ℝ)^2 ∧ (p.u.1:ℝ)^2+(p.u.2:ℝ)^2 ≤ w^2 := by
  have d₁ := proj_sq hb (x := p.frame.d) (y := p.frame.a)
    (by simp [Frame.pts]) (by simp [Frame.pts])
  have d₂ := proj_sq hb (x := p.frame.b) (y := p.frame.c)
    (by simp [Frame.pts]) (by simp [Frame.pts])
  rcases hp with ⟨hg,hk,hl⟩
  constructor
  · rcases nonzero hg with hu|hu
    · linarith [unit_sq hu, sq_nonneg (p.u.2:ℝ)]
    · linarith [unit_sq hu, sq_nonneg (p.u.1:ℝ)]
  have side (k : ℤ) (hk : k ≠ 0) (v : ℝ) : v^2 ≤ ((k:ℝ)*v)^2 := by
    rw [mul_pow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (unit_sq hk) (sq_nonneg v)
  rcases p with ⟨⟨x,y⟩,⟨u,v⟩,k,l⟩
  change k ≠ 0 at hk
  change l ≠ 0 at hl
  simp only [project,Code.frame,Int.cast_add,Int.cast_sub,Int.cast_mul] at d₁ d₂
  change (u:ℝ)^2 + (v:ℝ)^2 ≤ w^2
  have ortho : (a*u+b*v)^2 + (b*u-a*v)^2 = (u:ℝ)^2+(v:ℝ)^2 := by
    calc
      _ = (a^2+b^2)*((u:ℝ)^2+(v:ℝ)^2) := by ring
      _ = _ := by rw [hn,one_mul]
  linarith only [ortho,d₁,d₂,side k hk (a*u+b*v),side l hl (b*u-a*v)]

theorem band_axes (p : Code) (hp : Legal p) {a b t w : ℝ} (hn : a^2+b^2=1)
    (hb : InBand p.frame.pts a b t w) (hw : w^2 < 2) : p.u.1 = 0 ∨ p.u.2 = 0 := by
  by_contra! he
  linarith [(primitive_band p hp hn hb).2,unit_sq he.1,unit_sq he.2]

theorem thin_empty (P : Finset Pt) {a b t w : ℝ} (hn : a^2+b^2=1)
    (hb : InBand P a b t w) (hw : 0 ≤ w) (hw' : w < 1) : IsEmpty (Shapes P) := by
  constructor
  rintro ⟨s,hs,hr⟩
  obtain ⟨⟨p,hp,he⟩⟩ := (count_checked.1 s).1.mp hr
  have hb' : InBand p.frame.pts a b t w := by
    rw [he]
    exact fun z hz => hb z (hs hz)
  obtain ⟨h₁,h₂⟩ := primitive_band p hp hn hb'
  nlinarith [mul_lt_mul_of_pos_right hw' (show 0 < 1+w by linarith)]

#print axioms primitive_band
#print axioms band_axes
#print axioms thin_empty
end LatticeRect

