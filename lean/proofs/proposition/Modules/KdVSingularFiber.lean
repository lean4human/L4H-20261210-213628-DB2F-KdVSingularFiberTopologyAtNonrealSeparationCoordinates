import Mathlib

namespace KdV

open Polynomial Complex

private theorem derivative_root_between (p : Polynomial ℝ) {x y : ℝ}
    (hxy : x < y) (hx : p.eval x = 0) (hy : p.eval y = 0) :
    ∃ t ∈ Set.Ioo x y, p.derivative.eval t = 0 := by
  obtain ⟨t,ht,hd⟩ := exists_deriv_eq_zero hxy p.continuous.continuousOn (hx.trans hy.symm)
  exact ⟨t,ht,p.deriv ▸ hd⟩

theorem two_second_derivative_roots (p : Polynomial ℝ) {x₁ x₂ x₃ x₄ : ℝ}
    (h₁ : x₁ < x₂) (h₂ : x₂ < x₃) (h₃ : x₃ < x₄)
    (e₁ : p.eval x₁ = 0) (e₂ : p.eval x₂ = 0) (e₃ : p.eval x₃ = 0) (e₄ : p.eval x₄ = 0) :
    ∃ r s : ℝ, r < s ∧ p.derivative.derivative.eval r = 0 ∧ p.derivative.derivative.eval s = 0 := by
  obtain ⟨x,hx,ex⟩ := derivative_root_between p h₁ e₁ e₂
  obtain ⟨y,hy,ey⟩ := derivative_root_between p h₂ e₂ e₃
  obtain ⟨z,hz,ez⟩ := derivative_root_between p h₃ e₃ e₄
  obtain ⟨r,hr,er⟩ := derivative_root_between p.derivative (hx.2.trans hy.1) ex ey
  obtain ⟨s,hs,es⟩ := derivative_root_between p.derivative (hy.2.trans hz.1) ey ez
  exact ⟨r,s,hr.2.trans hs.1,er,es⟩

private theorem cubic_unique (b d : ℝ) (hb : 0 < b) :
    Set.Subsingleton {x : ℝ | 5*x^3-3*d*x^2+3*b*x-d*b=0} := by
  let f (x : ℝ) := x*(5*x^2+3*b)/(3*x^2+b)
  have hp (x : ℝ) : 0 < 3*x^2+b := by positivity
  have hd (x : ℝ) :
      HasDerivAt f ((15*x^4+6*b*x^2+3*b^2)/(3*x^2+b)^2) x := by
    have h := hasDerivAt_id x
    have hn := h.mul (((h.pow 2).const_mul 5).add_const (3*b))
    have hm := ((h.pow 2).const_mul 3).add_const b
    convert hn.div hm (hp x).ne' using 1
    · rfl
    · simp
      ring
  have hmono : StrictMono f := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hd x).deriv]
    positivity
  intro x hx y hy
  apply hmono.injective
  have eq_d (t : ℝ) (ht : 5*t^3-3*d*t^2+3*b*t-d*b=0) : f t=d := by
    apply (div_eq_iff (hp t).ne').2
    linear_combination ht
  exact (eq_d x hx).trans (eq_d y hy).symm

private theorem conjugate_eval (p : Polynomial ℝ) (r : ℂ) :
    (p.map (algebraMap ℝ ℂ)).eval (star r) = star ((p.map (algebraMap ℝ ℂ)).eval r) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add, star_add, hp, hq]
  | monomial n a => simp

private theorem no_multiple (p : Polynomial ℝ) (hm : p.Monic) (hd : p.natDegree=5)
    (hreal : ∃ x y : ℝ, x < y ∧ p.derivative.derivative.eval x = 0 ∧
      p.derivative.derivative.eval y = 0)
    (r : ℂ) (hi : r.im ≠ 0) :
    ¬ ((p.map (algebraMap ℝ ℂ)).IsRoot r ∧
      (p.map (algebraMap ℝ ℂ)).derivative.IsRoot r) := by
  intro ⟨hR,hD⟩
  let M := p.map (algebraMap ℝ ℂ)
  have hM : M ≠ 0 := (hm.map (algebraMap ℝ ℂ)).ne_zero
  have hR' : M.IsRoot (star r) := by
    change M.eval (star r) = 0
    rw [conjugate_eval]
    simp [hR.eq_zero]
  have hD' : M.derivative.IsRoot (star r) := by
    change M.derivative.eval (star r) = 0
    rw [show M.derivative = p.derivative.map (algebraMap ℝ ℂ) by simp [M, derivative_map],
      conjugate_eval, ← derivative_map]
    exact star_eq_zero.mpr hD.eq_zero
  have hsep : r ≠ star r := by
    intro h
    have hx := congrArg Complex.im h
    change r.im = -r.im at hx
    exact hi (by linarith)
  have hCoprime : IsCoprime ((X-C r)^2) ((X-C (star r))^2) :=
    ((isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hsep).isUnit).pow_left).pow_right
  have hdiv (z : ℂ) (hz : M.IsRoot z) (hzd : M.derivative.IsRoot z) : (X-C z)^2 ∣ M := by
    rw [← le_rootMultiplicity_iff hM]
    have h := (one_lt_rootMultiplicity_iff_isRoot hM).2 ⟨hz,hzd⟩
    omega
  have hdiv' := hCoprime.mul_dvd (hdiv r hR hD) (hdiv (star r) hR' hD')
  let Q : Polynomial ℝ := (X-C r.re)^2+C (r.im^2)
  have hQ : Q.map (algebraMap ℝ ℂ) = (X-C r)*(X-C (star r)) := by
    have he : r + star r = ((2 * r.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    have hm : r * star r = ((r.re^2+r.im^2 : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
        simp [Complex.mul_re]
        ring
      · rw [Complex.ofReal_im]
        simp [Complex.mul_im]
        ring
    calc
      _ = X^2-C (r+star r)*X+C (r*star r) := by
        simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
          map_X, map_C, he, hm, RCLike.algebraMap_eq_ofReal, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
          map_add, map_mul, map_pow, map_ofNat]
        ring_nf
        rfl
      _ = _ := by simp only [map_add,map_mul]; ring
  have hdvd : Q^2 ∣ p := by
    apply (map_dvd_map' (algebraMap ℝ ℂ)).mp
    rw [Polynomial.map_pow, hQ, mul_pow]
    exact hdiv'
  obtain ⟨S,hS⟩ := hdvd
  have hQm : Q.Monic := by
    apply Monic.add_of_left ((monic_X_sub_C r.re).pow 2)
    rw [degree_pow, degree_X_sub_C]
    exact degree_C_le.trans_lt (by norm_num)
  have hQd : Q.natDegree=2 := by
    unfold Q
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hS0 : S ≠ 0 := by intro he; rw [he,mul_zero] at hS; exact hm.ne_zero hS
  have hSm : S.Monic := by
    have hh := hm.leadingCoeff
    rw [hS,leadingCoeff_mul,(hQm.pow 2).leadingCoeff,one_mul] at hh
    exact hh
  have hSd : S.natDegree=1 := by
    rw [hS,natDegree_mul (pow_ne_zero _ hQm.ne_zero) hS0,natDegree_pow,hQd] at hd
    omega
  let d := -(S.coeff 0)-r.re
  have hfactor : p = Q^2*(X-C (d+r.re)) := by
    rw [hS,hSm.eq_X_add_C hSd]
    simp [d,sub_eq_add_neg]
  have hform (x : ℝ) : p.derivative.derivative.eval x =
      4*(5*(x-r.re)^3-3*d*(x-r.re)^2+3*r.im^2*(x-r.re)-d*r.im^2) := by
    rw [hfactor]
    unfold Q
    simp [derivative_mul, derivative_pow, derivative_add, derivative_sub]
    ring
  obtain ⟨x,y,hxy,hx,hy⟩ := hreal
  rw [hform] at hx hy
  have hxy' : x-r.re = y-r.re := cubic_unique (r.im^2) d (sq_pos_of_ne_zero hi)
    (show 5*(x-r.re)^3-3*d*(x-r.re)^2+3*r.im^2*(x-r.re)-d*r.im^2=0 by linarith)
    (show 5*(y-r.re)^3-3*d*(y-r.re)^2+3*r.im^2*(y-r.re)-d*r.im^2=0 by linarith)
  linarith

end KdV

namespace KdVMomentum

open Polynomial Complex
open scoped Topology

abbrev Phase := Fin 4 → ℝ

noncomputable def root (x : Phase) : ℂ :=
  ⟨-(x 0)/2, Real.sqrt (4*x 1-(x 0)^2)/2⟩

noncomputable def reduced (c : Polynomial ℝ) (x : Phase) : ℝ × ℝ :=
  let w := x 0
  let z := x 1
  (w^4-3*w^2*z+z^2+c.coeff 4*(-w^3+2*w*z)+c.coeff 3*(w^2-z)-c.coeff 2*w+c.coeff 1,
    w^3*z-2*w*z^2+c.coeff 4*(-w^2*z+z^2)+c.coeff 3*w*z-c.coeff 2*z+c.coeff 0)

noncomputable def momentum (c : Polynomial ℝ) (x : Phase) : ℝ × ℝ :=
  ((2*x 2*x 3+x 0*(x 3)^2)/2+(reduced c x).1,
    (-(x 2)^2-2*x 0*x 2*x 3+(x 1-(x 0)^2)*(x 3)^2)/2-(reduced c x).2)

noncomputable def momentumCoordinate (x : Phase) : ℂ :=
  (x 2 : ℂ) + ((x 0 : ℂ) + root x) * (x 3 : ℂ)

theorem root_im_pos (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    0 < (root x).im := div_pos (Real.sqrt_pos.2 (by linarith)) (by norm_num)

private theorem root_quadratic (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    root x ^ 2 + (x 0 : ℂ) * root x + (x 1 : ℂ) = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ 4*x 1-(x 0)^2 by linarith)
  apply Complex.ext
  · simp [root, pow_two, Complex.mul_re]
    simp only [pow_two] at hs
    linear_combination -hs / 4
  · simp [root, pow_two, Complex.mul_im]
    ring

private theorem reduce_eval (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    (c.map (algebraMap ℝ ℂ)).eval (root x) =
      ((reduced c x).1 : ℂ)*root x + ((reduced c x).2 : ℂ) := by
  let r := root x
  let Cc := c.map (algebraMap ℝ ℂ)
  have hdeg : Cc.natDegree < 6 := by simp [Cc, hd]
  have h5 : c.coeff 5=1 := hd ▸ hm.coeff_natDegree
  change Cc.eval r = _
  rw [eval_eq_sum_range' hdeg]
  simp only [Cc, coeff_map, Finset.sum_range_succ, Finset.sum_range_zero, h5, map_one,
    RCLike.algebraMap_eq_ofReal]
  change _ = ((reduced c x).1 : ℂ)*r + ((reduced c x).2 : ℂ)
  unfold reduced
  push_cast
  let w : ℂ := x 0
  let z : ℂ := x 1
  linear_combination
    (r^3+(c.coeff 4-w)*r^2+(c.coeff 3-c.coeff 4*w+w^2-z)*r+
      (c.coeff 2-c.coeff 3*w+c.coeff 4*w^2-w^3+2*w*z-c.coeff 4*z))*root_quadratic x hx

theorem separation (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    ((momentum c x).1 : ℂ)*root x - ((momentum c x).2 : ℂ) =
      (c.map (algebraMap ℝ ℂ)).eval (root x) + (momentumCoordinate x)^2/2 := by
  rw [reduce_eval c hm hd x hx]
  unfold momentum momentumCoordinate
  push_cast
  linear_combination -((x 3 : ℂ)^2 / 2) * root_quadratic x hx

private theorem root_diff (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    DifferentiableAt ℝ root x := by
  have he : root = fun y : Phase =>
      ((-(y 0)/2 : ℝ) : ℂ) + ((Real.sqrt (4*y 1-(y 0)^2)/2 : ℝ) : ℂ)*I := by
    funext y
    apply Complex.ext <;> simp [root, Complex.mul_re, Complex.mul_im]
  rw [he]
  have hs : DifferentiableAt ℝ (fun y : Phase => Real.sqrt (4*y 1-(y 0)^2)) x := by
    apply DifferentiableAt.sqrt
    · fun_prop
    · linarith
  fun_prop

private theorem directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Phase → F} {x : Phase} (hf : DifferentiableAt ℝ f x) (v : Phase) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

private theorem coord_line (x v : Phase) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => ((x+t • v) i : ℂ)) (v i : ℂ) 0 := by
  have h : HasDerivAt (fun t : ℝ => (x+t • v) i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem remaining_in_region (x v : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ((x+t • v) 0)^2 - 4*(x+t • v) 1 < 0 := by
  have he : ContinuousAt (fun t : ℝ => ((x+t • v) 0)^2 - 4*(x+t • v) 1) 0 := by
    fun_prop
  apply he.eventually_lt continuousAt_const
  simpa using hx

private theorem root_derivative_relation (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) (v : Phase) :
    (2*root x + (x 0 : ℂ)) * fderiv ℝ root x v =
      -((v 0 : ℂ)*root x + (v 1 : ℂ)) := by
  have hR := directional (root_diff x hx) v
  have hW := coord_line x v 0
  have hZ := coord_line x v 1
  have h := ((hR.pow 2).add (hW.mul hR)).add hZ
  have he : (fun t : ℝ => root (x+t • v)^2 + ((x+t • v) 0 : ℂ)*root (x+t • v) +
      ((x+t • v) 1 : ℂ)) =ᶠ[𝓝 0] (fun _ => (0:ℂ)) :=
    (remaining_in_region x v hx).mono fun t ht => root_quadratic (x+t • v) ht
  have hz := h.congr_of_eventuallyEq he.symm
  have hzero := hz.deriv
  simp only [deriv_const, zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hzero
  linear_combination -hzero

private theorem momentum_derivative_relation (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) (v : Phase) :
    let R := fderiv ℝ root x v
    let D := fderiv ℝ (momentum c) x v
    let q := momentumCoordinate x
    ((D.1 : ℝ) : ℂ)*root x - (D.2 : ℂ) =
      ((c.map (algebraMap ℝ ℂ)).derivative.eval (root x) - ((momentum c x).1 : ℂ))*R +
      q*((v 2 : ℂ) + ((x 0 : ℂ)+root x)*(v 3 : ℂ) +
        ((v 0 : ℂ)+R)*(x 3 : ℂ)) := by
  dsimp only
  let Cc := c.map (algebraMap ℝ ℂ)
  let line (t : ℝ) := x+t • v
  have hmom : DifferentiableAt ℝ (momentum c) x := by
    unfold momentum reduced
    dsimp only
    fun_prop
  have hM := directional hmom v
  have hM₁ : HasDerivAt (fun t => (momentum c (line t)).1)
      (fderiv ℝ (momentum c) x v).1 0 := by
    simpa [line] using hM.hasFDerivAt.fst.hasDerivAt
  have hM₂ : HasDerivAt (fun t => (momentum c (line t)).2)
      (fderiv ℝ (momentum c) x v).2 0 := by
    simpa [line] using hM.hasFDerivAt.snd.hasDerivAt
  have hE := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hM₁
  have hJ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hM₂
  have hR := directional (root_diff x hx) v
  have hW := coord_line x v 0
  have hP := coord_line x v 2
  have hQ := coord_line x v 3
  have hq := hP.add ((hW.add hR).mul hQ)
  have hc := ((Cc.hasDerivAt (root x)).hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasDerivAt_of_eq 0 hR (by simp)
  have hLeft := (hE.mul hR).sub hJ
  have hRight := hc.add ((hq.pow 2).div_const 2)
  have he : (fun t : ℝ => ((momentum c (line t)).1 : ℂ)*root (line t) -
      ((momentum c (line t)).2 : ℂ)) =ᶠ[𝓝 0]
      (fun t => Cc.eval (root (line t)) + (momentumCoordinate (line t))^2/2) :=
    (remaining_in_region x v hx).mono fun t ht => separation c hm hd (line t) ht
  have heq := (hLeft.congr_of_eventuallyEq he.symm).unique hRight
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, line, zero_smul, add_zero,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at heq
  have hc' :
      ((ContinuousLinearMap.toSpanSingleton ℂ (Cc.derivative.eval (root x))).restrictScalars ℝ)
          (fderiv ℝ root x v) =
        fderiv ℝ root x v * Cc.derivative.eval (root x) := by
    rfl
  rw [hc'] at heq
  unfold momentumCoordinate
  linear_combination heq

private theorem real_span (r : ℂ) (hi : r.im ≠ 0) (z : ℂ) :
    ∃ a b : ℝ, (a : ℂ)*r + (b : ℂ) = z := by
  refine ⟨z.im/r.im, z.re-(z.im/r.im)*r.re, ?_⟩
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im, hi]

private theorem real_pair_inj (r : ℂ) (hi : r.im ≠ 0) :
    Function.Injective (fun p : ℝ × ℝ => (p.1 : ℂ)*r - (p.2 : ℂ)) := by
  intro p q h
  have he := congrArg Complex.im h
  simp [Complex.mul_im] at he
  have hp : p.1 = q.1 := he.resolve_right hi
  have hj := congrArg Complex.re h
  simp [Complex.mul_re, hp] at hj
  exact Prod.ext hp hj

private theorem momentum_zero (x : Phase) (hi : (root x).im ≠ 0) :
    momentumCoordinate x = 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro h
    have hz := congrArg Complex.im h
    simp [momentumCoordinate, Complex.mul_im] at hz
    have hp := hz.resolve_left hi
    exact ⟨by simpa [momentumCoordinate, hp] using congrArg Complex.re h, hp⟩
  · rintro ⟨hp,hq⟩
    simp [momentumCoordinate, hp, hq]

theorem classify_rank (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    let d := (c.map (algebraMap ℝ ℂ)).derivative.eval (root x)
    let E := (momentum c x).1
    let T := fderiv ℝ (momentum c) x
    (¬ Function.Surjective T ↔ momentumCoordinate x = 0 ∧ d = (E : ℂ)) ∧
      (momentumCoordinate x = 0 ∧ d = (E : ℂ) → T = 0) := by
  dsimp only
  let r := root x
  let q := momentumCoordinate x
  let D := (c.map (algebraMap ℝ ℂ)).derivative.eval r - ((momentum c x).1 : ℂ)
  let T := fderiv ℝ (momentum c) x
  have hri : r.im ≠ 0 := (root_im_pos x hx).ne'
  have hA : 2*r + (x 0 : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    norm_num [Complex.mul_im] at hh
    exact hri hh
  have hdiff (v : Phase) := momentum_derivative_relation c hm hd x hx v
  have hbase (v : Phase) := root_derivative_relation x hx v
  have hzero (hq : q = 0) (hD : D = 0) : T = 0 := by
    ext v : 1
    apply real_pair_inj r hri
    change ((T v).1 : ℂ)*r - ((T v).2 : ℂ) = (0:ℂ)*r-0
    have he := hdiff v
    change _ = D * _ + q * _ at he
    simpa [hq,hD] using he
  have hsurj_q (hq : q ≠ 0) : Function.Surjective T := by
    intro y
    let z := (y.1 : ℂ)*r - (y.2 : ℂ)
    obtain ⟨a,b,hab⟩ := real_span ((x 0 : ℂ)+r) (by simpa using hri) (z/q)
    let v : Phase := ![0,0,b,a]
    have hroot0 : fderiv ℝ root x v = 0 := by
      have hh := hbase v
      change (2*r+(x 0 : ℂ))*fderiv ℝ root x v = -((0:ℂ)*r+0) at hh
      exact (mul_eq_zero.mp (by simpa using hh)).resolve_left hA
    refine ⟨v, real_pair_inj r hri ?_⟩
    change ((T v).1 : ℂ)*r - ((T v).2 : ℂ) = z
    have he := hdiff v
    change _ = D * fderiv ℝ root x v +
      q*((b : ℂ) + ((x 0 : ℂ)+r)*(a : ℂ) +
        ((0 : ℂ)+fderiv ℝ root x v)*(x 3 : ℂ)) at he
    rw [hroot0] at he
    simp only [zero_add, mul_zero, zero_mul, add_zero] at he
    have hab' : (b:ℂ) + ((x 0 : ℂ)+r)*(a:ℂ) = z/q := by
      rw [add_comm, mul_comm ((x 0 : ℂ)+r), hab]
    rw [hab', mul_div_cancel₀ _ hq] at he
    exact he
  have hsurj_D (hq : q = 0) (hD : D ≠ 0) : Function.Surjective T := by
    intro y
    let z := (y.1 : ℂ)*r - (y.2 : ℂ)
    let want := z/D
    obtain ⟨a,b,hab⟩ := real_span r hri (-(2*r+(x 0 : ℂ))*want)
    let v : Phase := ![a,b,0,0]
    have hroot : fderiv ℝ root x v = want := by
      have hh := hbase v
      change (2*r+(x 0 : ℂ))*fderiv ℝ root x v = -((a:ℂ)*r+(b:ℂ)) at hh
      rw [hab, neg_mul, neg_neg] at hh
      exact (mul_right_inj' hA).mp hh
    refine ⟨v, real_pair_inj r hri ?_⟩
    change ((T v).1 : ℂ)*r - ((T v).2 : ℂ) = z
    have he := hdiff v
    change _ = D * fderiv ℝ root x v + q * _ at he
    rw [hroot,hq,zero_mul,add_zero,mul_div_cancel₀ _ hD] at he
    exact he
  change (¬ Function.Surjective T ↔ q=0 ∧ _) ∧ (q=0 ∧ _ → T=0)
  refine ⟨⟨fun hc => ?_, fun h => ?_⟩, fun h => hzero h.1 (sub_eq_zero.mpr h.2)⟩
  · have hq : q=0 := by by_contra h; exact hc (hsurj_q h)
    have hD : D=0 := by by_contra h; exact hc (hsurj_D hq h)
    exact ⟨hq, sub_eq_zero.mp hD⟩
  · rw [hzero h.1 (sub_eq_zero.mpr h.2)]
    intro hs
    obtain ⟨v,hv⟩ := hs (1,0)
    have he := congrArg Prod.fst hv
    norm_num at he

end KdVMomentum


namespace KdV
open Polynomial Complex

noncomputable def quintic (a4 a3 a2 a1 a0 : ℝ) : Polynomial ℝ :=
  X^5 + C a4*X^4 + C a3*X^3 + C a2*X^2 + C a1*X + C a0

theorem quintic_monic (a4 a3 a2 a1 a0 : ℝ) : (quintic a4 a3 a2 a1 a0).Monic := by
  unfold quintic
  monicity!

theorem quintic_degree (a4 a3 a2 a1 a0 : ℝ) : (quintic a4 a3 a2 a1 a0).natDegree = 5 := by
  unfold quintic
  compute_degree!

theorem no_affine_multiple (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree=5)
    (hreal : ∃ x y : ℝ, x < y ∧ c.derivative.derivative.eval x = 0 ∧
      c.derivative.derivative.eval y = 0)
    (E J : ℝ) (r : ℂ) (hi : r.im ≠ 0) :
    ¬ (r * (E : ℂ) - (J : ℂ) - (c.map (algebraMap ℝ ℂ)).eval r = 0 ∧
      (E : ℂ) - (c.map (algebraMap ℝ ℂ)).derivative.eval r = 0) := by
  let p := c - (C E*X - C J)
  have hdeg_c : c.degree = 5 := by rw [degree_eq_natDegree hm.ne_zero,hd]; rfl
  have hdeg_l : (C E*X - C J : Polynomial ℝ).degree < 5 := by compute_degree!
  have hpm : p.Monic := hm.sub_of_left (hdeg_c ▸ hdeg_l)
  have hpd : p.natDegree=5 := by
    have he : p.degree=5 := (degree_sub_eq_left_of_degree_lt (hdeg_c ▸ hdeg_l)).trans hdeg_c
    exact natDegree_eq_of_degree_eq_some he
  have hpp : p.derivative.derivative = c.derivative.derivative := by
    simp [p,derivative_sub,derivative_mul]
  intro ⟨h₁,h₂⟩
  apply no_multiple p hpm hpd (hpp ▸ hreal) r hi
  constructor
  · change (p.map (algebraMap ℝ ℂ)).eval r = 0
    simp only [p, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, eval_sub, eval_mul,
      eval_C, eval_X]
    linear_combination -h₁
  · change (p.map (algebraMap ℝ ℂ)).derivative.eval r = 0
    simp only [p, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X,
      derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, mul_one,
      zero_add, sub_zero, eval_sub, eval_C]
    linear_combination -h₂

abbrev Tuple := ℝ × ℝ × ℝ × ℝ

noncomputable def tuple (c : Polynomial ℝ) (x : Tuple) : ℝ × ℝ :=
  KdVMomentum.momentum c ![x.1,x.2.1,x.2.2.1,x.2.2.2]

private noncomputable def toTuple : KdVMomentum.Phase →L[ℝ] Tuple :=
  (ContinuousLinearMap.proj 0).prod ((ContinuousLinearMap.proj 1).prod
    ((ContinuousLinearMap.proj 2).prod (ContinuousLinearMap.proj 3)))

theorem tuple_regular (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (hreal : ∃ x y : ℝ, x < y ∧ c.derivative.derivative.eval x = 0 ∧
      c.derivative.derivative.eval y = 0)
    (x : Tuple) (hx : x.1^2-4*x.2.1<0) :
    Function.Surjective (fderiv ℝ (tuple c) x) := by
  by_contra hs
  let v : KdVMomentum.Phase := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  have he : toTuple v = x := rfl
  have hvc : (v 0)^2-4*v 1<0 := hx
  have htuple : DifferentiableAt ℝ (tuple c) x := by
    unfold tuple KdVMomentum.momentum KdVMomentum.reduced
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change DifferentiableAt ℝ (fun y : Tuple =>
      let w := y.1
      let z := y.2.1
      let p := y.2.2.1
      let q := y.2.2.2
      ((2*p*q+w*q^2)/2+
        (w^4-3*w^2*z+z^2+c.coeff 4*(-w^3+2*w*z)+c.coeff 3*(w^2-z)-c.coeff 2*w+c.coeff 1),
       (-p^2-2*w*p*q+(z-w^2)*q^2)/2-
        (w^3*z-2*w*z^2+c.coeff 4*(-w^2*z+z^2)+c.coeff 3*w*z-c.coeff 2*z+c.coeff 0))) x
    fun_prop
  have hcomp : tuple c ∘ toTuple = KdVMomentum.momentum c := by
    funext y
    change KdVMomentum.momentum c ![y 0,y 1,y 2,y 3] = KdVMomentum.momentum c y
    congr 1
    ext i
    fin_cases i <;> rfl
  have hchain : fderiv ℝ (KdVMomentum.momentum c) v =
      (fderiv ℝ (tuple c) x).comp toTuple := by
    rw [← hcomp, fderiv_comp]
    · rw [he, ContinuousLinearMap.fderiv]
    · simpa [he] using htuple
    · exact toTuple.differentiableAt
  have hn : ¬ Function.Surjective (fderiv ℝ (KdVMomentum.momentum c) v) := by
    rw [hchain]
    intro h
    apply hs
    intro y
    obtain ⟨u,hu⟩ := h y
    exact ⟨toTuple u,hu⟩
  obtain ⟨hq,hE⟩ := (KdVMomentum.classify_rank c hm hd v hvc).1.mp hn
  let r := KdVMomentum.root v
  let E := (KdVMomentum.momentum c v).1
  let J := (KdVMomentum.momentum c v).2
  have hsep := KdVMomentum.separation c hm hd v hvc
  rw [hq] at hsep
  exact no_affine_multiple c hm hd hreal E J r (KdVMomentum.root_im_pos v hvc).ne'
    ⟨by dsimp [E,J,r]; linear_combination hsep,
      by dsimp [E,r]; rw [hE]; ring⟩

theorem factor_nonreal_double (p : Polynomial ℝ) (hm : p.Monic) (hd : p.natDegree=5)
    (r : ℂ) (hi : r.im ≠ 0)
    (hR : (p.map (algebraMap ℝ ℂ)).IsRoot r)
    (hD : (p.map (algebraMap ℝ ℂ)).derivative.IsRoot r) :
    ∃ d : ℝ, p=((X-C r.re)^2+C (r.im^2))^2*(X-C d) := by
  let M := p.map (algebraMap ℝ ℂ)
  have hM : M ≠ 0 := (hm.map (algebraMap ℝ ℂ)).ne_zero
  have hR' : M.IsRoot (star r) := by
    change M.eval (star r) = 0
    rw [conjugate_eval]
    simp [hR.eq_zero]
  have hD' : M.derivative.IsRoot (star r) := by
    change M.derivative.eval (star r) = 0
    rw [show M.derivative = p.derivative.map (algebraMap ℝ ℂ) by simp [M, derivative_map],
      conjugate_eval, ← derivative_map]
    exact star_eq_zero.mpr hD.eq_zero
  have hsep : r ≠ star r := by
    intro h
    have hx := congrArg Complex.im h
    change r.im = -r.im at hx
    exact hi (by linarith)
  have hCoprime : IsCoprime ((X-C r)^2) ((X-C (star r))^2) :=
    ((isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hsep).isUnit).pow_left).pow_right
  have hdiv (z : ℂ) (hz : M.IsRoot z) (hzd : M.derivative.IsRoot z) : (X-C z)^2 ∣ M := by
    rw [← le_rootMultiplicity_iff hM]
    have h := (one_lt_rootMultiplicity_iff_isRoot hM).2 ⟨hz,hzd⟩
    omega
  have hdiv' := hCoprime.mul_dvd (hdiv r hR hD) (hdiv (star r) hR' hD')
  let Q : Polynomial ℝ := (X-C r.re)^2+C (r.im^2)
  have hQ : Q.map (algebraMap ℝ ℂ) = (X-C r)*(X-C (star r)) := by
    have he : r + star r = ((2 * r.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    have hm : r * star r = ((r.re^2+r.im^2 : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
        simp [Complex.mul_re]
        ring
      · rw [Complex.ofReal_im]
        simp [Complex.mul_im]
        ring
    calc
      _ = X^2-C (r+star r)*X+C (r*star r) := by
        simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
          map_X, map_C, he, hm, RCLike.algebraMap_eq_ofReal, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
          map_add, map_mul, map_pow, map_ofNat]
        ring_nf
        rfl
      _ = _ := by simp only [map_add,map_mul]; ring
  have hdvd : Q^2 ∣ p := by
    apply (map_dvd_map' (algebraMap ℝ ℂ)).mp
    rw [Polynomial.map_pow, hQ, mul_pow]
    exact hdiv'
  obtain ⟨S,hS⟩ := hdvd
  have hQm : Q.Monic := by
    apply Monic.add_of_left ((monic_X_sub_C r.re).pow 2)
    rw [degree_pow, degree_X_sub_C]
    exact degree_C_le.trans_lt (by norm_num)
  have hQd : Q.natDegree=2 := by
    unfold Q
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hS0 : S ≠ 0 := by intro he; rw [he,mul_zero] at hS; exact hm.ne_zero hS
  have hSm : S.Monic := by
    have hh := hm.leadingCoeff
    rw [hS,leadingCoeff_mul,(hQm.pow 2).leadingCoeff,one_mul] at hh
    exact hh
  have hSd : S.natDegree=1 := by
    rw [hS,natDegree_mul (pow_ne_zero _ hQm.ne_zero) hS0,natDegree_pow,hQd] at hd
    omega
  let d := -(S.coeff 0)-r.re
  have hfactor : p = Q^2*(X-C (d+r.re)) := by
    rw [hS,hSm.eq_X_add_C hSd]
    simp [d,sub_eq_add_neg]
  exact ⟨d+r.re,hfactor⟩

theorem affine_factor (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree=5)
    (E J : ℝ) (r : ℂ) (hi : r.im ≠ 0)
    (h₁ : r * (E : ℂ) - (J : ℂ) - (c.map (algebraMap ℝ ℂ)).eval r = 0)
    (h₂ : (E : ℂ) - (c.map (algebraMap ℝ ℂ)).derivative.eval r = 0) :
    ∃ d : ℝ, c-(C E*X-C J)=((X-C r.re)^2+C (r.im^2))^2*(X-C d) := by
  let p := c - (C E*X - C J)
  have hdeg_c : c.degree = 5 := by rw [degree_eq_natDegree hm.ne_zero,hd]; rfl
  have hdeg_l : (C E*X - C J : Polynomial ℝ).degree < 5 := by compute_degree!
  have hpm : p.Monic := hm.sub_of_left (hdeg_c ▸ hdeg_l)
  have hpd : p.natDegree=5 := by
    have he : p.degree=5 := (degree_sub_eq_left_of_degree_lt (hdeg_c ▸ hdeg_l)).trans hdeg_c
    exact natDegree_eq_of_degree_eq_some he
  apply factor_nonreal_double p hpm hpd r hi
  · change (p.map (algebraMap ℝ ℂ)).eval r = 0
    simp only [p, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, eval_sub, eval_mul,
      eval_C, eval_X]
    linear_combination -h₁
  · change (p.map (algebraMap ℝ ℂ)).derivative.eval r = 0
    simp only [p, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X,
      derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, mul_one,
      zero_add, sub_zero, eval_sub, eval_C]
    linear_combination -h₂

theorem tuple_multiple (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (x : Tuple) (hx : x.1^2-4*x.2.1<0)
    (hs : ¬Function.Surjective (fderiv ℝ (tuple c) x)) :
    let value := tuple c x
    ∃ r : ℂ, 0<r.im ∧
      r*(value.1 : ℂ)-(value.2 : ℂ)-(c.map (algebraMap ℝ ℂ)).eval r=0 ∧
      (value.1 : ℂ)-(c.map (algebraMap ℝ ℂ)).derivative.eval r=0 := by
  let v : KdVMomentum.Phase := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  have he : toTuple v = x := rfl
  have hvc : (v 0)^2-4*v 1<0 := hx
  have htuple : DifferentiableAt ℝ (tuple c) x := by
    unfold tuple KdVMomentum.momentum KdVMomentum.reduced
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change DifferentiableAt ℝ (fun y : Tuple =>
      let w := y.1
      let z := y.2.1
      let p := y.2.2.1
      let q := y.2.2.2
      ((2*p*q+w*q^2)/2+
        (w^4-3*w^2*z+z^2+c.coeff 4*(-w^3+2*w*z)+c.coeff 3*(w^2-z)-c.coeff 2*w+c.coeff 1),
       (-p^2-2*w*p*q+(z-w^2)*q^2)/2-
        (w^3*z-2*w*z^2+c.coeff 4*(-w^2*z+z^2)+c.coeff 3*w*z-c.coeff 2*z+c.coeff 0))) x
    fun_prop
  have hcomp : tuple c ∘ toTuple = KdVMomentum.momentum c := by
    funext y
    change KdVMomentum.momentum c ![y 0,y 1,y 2,y 3] = KdVMomentum.momentum c y
    congr 1
    ext i
    fin_cases i <;> rfl
  have hchain : fderiv ℝ (KdVMomentum.momentum c) v =
      (fderiv ℝ (tuple c) x).comp toTuple := by
    rw [← hcomp, fderiv_comp]
    · rw [he, ContinuousLinearMap.fderiv]
    · simpa [he] using htuple
    · exact toTuple.differentiableAt
  have hn : ¬ Function.Surjective (fderiv ℝ (KdVMomentum.momentum c) v) := by
    rw [hchain]
    intro h
    apply hs
    intro y
    obtain ⟨u,hu⟩ := h y
    exact ⟨toTuple u,hu⟩
  obtain ⟨hq,hE⟩ := (KdVMomentum.classify_rank c hm hd v hvc).1.mp hn
  let r := KdVMomentum.root v
  let E := (KdVMomentum.momentum c v).1
  let J := (KdVMomentum.momentum c v).2
  have hsep := KdVMomentum.separation c hm hd v hvc
  rw [hq] at hsep
  refine ⟨r,KdVMomentum.root_im_pos v hvc,?_,?_⟩
  · change r*(E:ℂ)-(J:ℂ)-(c.map (algebraMap ℝ ℂ)).eval r=0
    dsimp [E,J,r]
    linear_combination hsep
  · change (E:ℂ)-(c.map (algebraMap ℝ ℂ)).derivative.eval r=0
    dsimp [E,r]
    rw [hE]
    ring

end KdV


namespace KdVFiber

abbrev Pair := ℝ × ℝ

def mul (w z : ℝ) (a b : Pair) : Pair :=
  (a.1*b.1-z*a.2*b.2, a.1*b.2+a.2*b.1-w*a.2*b.2)

def one : Pair := (1,0)

def remainder (w z u b : ℝ) : Pair :=
  (u^2+b^2-z, -2*u-w)

def norm (w z : ℝ) (a : Pair) : ℝ :=
  a.1*(a.1-w*a.2)+z*a.2^2

noncomputable def inv (w z : ℝ) (a : Pair) : Pair :=
  ((a.1-w*a.2)/norm w z a,-a.2/norm w z a)

theorem mul_comm (w z : ℝ) (a b : Pair) : mul w z a b=mul w z b a := by
  apply Prod.ext <;> simp [mul] <;> ring

theorem mul_assoc (w z : ℝ) (a b c : Pair) :
    mul w z (mul w z a b) c=mul w z a (mul w z b c) := by
  apply Prod.ext <;> simp [mul] <;> ring

theorem one_mul (w z : ℝ) (a : Pair) : mul w z one a=a := by
  apply Prod.ext <;> simp [mul,one]

theorem mul_inv (w z : ℝ) (a : Pair) (h : norm w z a ≠ 0) :
    mul w z a (inv w z a)=one := by
  apply Prod.ext
  · simp only [inv,mul,one]
    field_simp
    unfold norm
    ring
  · simp only [inv,mul,one]
    field_simp
    ring

theorem norm_remainder (w z u b : ℝ) :
    norm w z (remainder w z u b) =
      ((remainder w z u b).1+u*(remainder w z u b).2)^2 +
        b^2*(remainder w z u b).2^2 := by
  simp [norm,remainder]
  ring

theorem norm_remainder_ne_zero (w z u b : ℝ) (hb : b ≠ 0)
    (hwz : (w,z) ≠ (-2*u,u^2+b^2)) : norm w z (remainder w z u b) ≠ 0 := by
  intro he
  rw [norm_remainder] at he
  have hm : b*(remainder w z u b).2 = 0 := by
    apply eq_zero_of_mul_self_add_mul_self_eq_zero
      (b := (remainder w z u b).1+u*(remainder w z u b).2)
    linear_combination he
  have hg1 : (remainder w z u b).2=0 := (mul_eq_zero.mp hm).resolve_left hb
  have hg0 : (remainder w z u b).1=0 := by
    simpa [hg1] using he
  apply hwz
  exact Prod.ext (by dsimp [remainder] at hg1; linarith) (by dsimp [remainder] at hg0; linarith)

theorem square_zero_at_special (u b : ℝ) (hb : b ≠ 0) (a : Pair)
    (ha : mul (-2*u) (u^2+b^2) a a = 0) : a=0 := by
  have h₀ := congrArg Prod.fst ha
  have h₁ := congrArg Prod.snd ha
  change a.1*a.1-(u^2+b^2)*a.2*a.2=0 at h₀
  change a.1*a.2+a.2*a.1-(-2*u)*a.2*a.2=0 at h₁
  by_cases ha₂ : a.2=0
  · rw [ha₂] at h₀
    exact Prod.ext (by simpa using h₀) ha₂
  · have he : a.1 = -u*a.2 := by
      apply (mul_right_inj' ha₂).mp
      linear_combination h₁ / 2
    rw [he] at h₀
    have hc : 0 < b^2*a.2^2 := mul_pos (sq_pos_of_ne_zero hb) (sq_pos_of_ne_zero ha₂)
    nlinarith [h₀]

noncomputable def parameterBase (d A B : ℝ) : Pair :=
  ((2*A*B+2)/A^2,(B^2-2*d)/A^2)

theorem square_parameter (d A B : ℝ) (hA : A ≠ 0) :
    mul (parameterBase d A B).1 (parameterBase d A B).2 (B,A) (B,A) = (2*d,-2) := by
  apply Prod.ext <;> simp [mul,parameterBase] <;> field_simp <;> ring

theorem recover_parameter (w z d : ℝ) (a : Pair)
    (ha : mul w z a a=(2*d,-2)) :
    a.2 ≠ 0 ∧ parameterBase d a.2 a.1=(w,z) := by
  have h₀ := congrArg Prod.fst ha
  have h₁ := congrArg Prod.snd ha
  change a.1*a.1-z*a.2*a.2 = 2*d at h₀
  change a.1*a.2+a.2*a.1-w*a.2*a.2 = -2 at h₁
  have h : a.2 ≠ 0 := by
    intro hz
    norm_num [hz] at h₁
  refine ⟨h, Prod.ext ?_ ?_⟩
  · change (2*a.2*a.1+2)/a.2^2=w
    apply (div_eq_iff (pow_ne_zero _ h)).2
    linear_combination h₁
  · change (a.1^2-2*d)/a.2^2=z
    apply (div_eq_iff (pow_ne_zero _ h)).2
    linear_combination h₀

theorem parameter_discr (d A B : ℝ) (hA : A ≠ 0) :
    (parameterBase d A B).1^2-4*(parameterBase d A B).2=
      8*(A*B+d*A^2+1/2)/A^4 := by
  unfold parameterBase
  field_simp
  ring

noncomputable def positiveSection (w z d : ℝ) : Pair :=
  let k := w+2*d
  let a := Real.sqrt (2/(k+Real.sqrt (k^2-(w^2-4*z))))
  ((a^2*w-2)/(2*a),a)

theorem positiveSection_valid (w z d : ℝ) (hz : w^2-4*z<0) :
    let s := positiveSection w z d
    0<s.2 ∧ mul w z s s=(2*d,-2) := by
  let k := w+2*d
  let Δ := w^2-4*z
  let h := Real.sqrt (k^2-Δ)
  let A := Real.sqrt (2/(k+h))
  let B := (A^2*w-2)/(2*A)
  have hΔ : Δ<0 := hz
  have hrad : 0<k^2-Δ := by linarith [sq_nonneg k]
  have hs : h^2=k^2-Δ := Real.sq_sqrt hrad.le
  have hh : 0<h := Real.sqrt_pos.2 hrad
  have hk : 0<k+h := by
    by_contra! ht
    have hneg : h ≤ -k := by linarith
    have hle := mul_self_le_mul_self hh.le hneg
    nlinarith
  have hA : 0<A := Real.sqrt_pos.2 (div_pos (by norm_num) hk)
  have hA2 : A^2=2/(k+h) := Real.sq_sqrt (div_nonneg (by norm_num) hk.le)
  have he : A^2*(k+h)=2 := (eq_div_iff hk.ne').mp hA2
  have hquad : Δ*A^4-4*k*A^2+4=0 := by
    linear_combination A^4*hs + (A^2*(k-h)-2)*he
  change 0<A ∧ mul w z (B,A) (B,A)=(2*d,-2)
  refine ⟨hA,Prod.ext ?_ ?_⟩
  · change B*B-z*A*A=2*d
    unfold B
    field_simp [hA.ne']
    dsimp only [Δ,k] at hquad
    linear_combination hquad
  · change B*A+A*B-w*A*A= -2
    unfold B
    field_simp [hA.ne']
    ring

theorem square_rearrange (w z : ℝ) (g s : Pair) :
    mul w z (mul w z g s) (mul w z g s) = mul w z (mul w z g g) (mul w z s s) := by
  apply Prod.ext <;> simp [mul] <;> ring

theorem cancel_remainder (w z : ℝ) (g : Pair) (hg : norm w z g ≠ 0) :
    Function.Injective (mul w z g) := by
  intro a b hab
  have he := congrArg (mul w z (inv w z g)) hab
  have ha : mul w z (inv w z g) g = one :=
    (mul_comm w z (inv w z g) g).trans (mul_inv w z g hg)
  simpa only [← mul_assoc,ha,one_mul] using he

theorem quotient_fiber_equiv (w z d u b : ℝ) (hb : b ≠ 0)
    (hwz : (w,z) ≠ (-2*u,u^2+b^2)) (q : Pair) :
    let g := remainder w z u b
    mul w z q q = mul w z (mul w z g g) (2*d,-2) ↔
    ∃ s : Pair, mul w z g s=q ∧ mul w z s s=(2*d,-2) := by
  dsimp only
  let g := remainder w z u b
  have hg : norm w z g ≠ 0 := norm_remainder_ne_zero w z u b hb hwz
  have hinj := cancel_remainder w z g hg
  constructor
  · intro hq
    let s := mul w z (inv w z g) q
    have hs : mul w z g s=q := by
      unfold s
      rw [← mul_assoc,mul_inv w z g hg,one_mul]
    refine ⟨s,hs,hinj (hinj ?_)⟩
    calc
      mul w z g (mul w z g (mul w z s s)) =
          mul w z (mul w z g g) (mul w z s s) := (mul_assoc w z g g _).symm
      _ = mul w z q q := by rw [← square_rearrange,hs]
      _ = mul w z g (mul w z g (2*d,-2)) := by rw [← mul_assoc]; exact hq
  · rintro ⟨s,hs,hss⟩
    rw [← hs,square_rearrange,hss]

private theorem parameter_equation (w z d : ℝ) (s : Pair)
    (h : mul w z s s = (2*d,-2)) :
    (w^2-4*z)*s.2^4-4*(w+2*d)*s.2^2+4=0 := by
  have hB := congrArg Prod.fst h
  have hA := congrArg Prod.snd h
  change s.1*s.1-z*s.2*s.2=2*d at hB
  change s.1*s.2+s.2*s.1-w*s.2*s.2 = -2 at hA
  linear_combination 4*s.2^2*hB - (2*s.1*s.2+w*s.2^2-2)*hA

theorem positive_section_unique (w z d : ℝ) (hz : w^2-4*z<0) :
    ∀ s : Pair, 0<s.2 → mul w z s s=(2*d,-2) → s=positiveSection w z d := by
  intro s hp hs
  let t := positiveSection w z d
  obtain ⟨ht,hvalid⟩ := positiveSection_valid w z d hz
  have he₁ := parameter_equation w z d s hs
  have he₂ := parameter_equation w z d t hvalid
  have hsq : s.2^2=t.2^2 := by
    have hd :
        (s.2^2-t.2^2)*((w^2-4*z)*(s.2^2+t.2^2)-4*(w+2*d))=0 := by
      linear_combination he₁-he₂
    by_contra! hn
    have he := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hn)
    have hbad : (w^2-4*z)*s.2^2*t.2^2=4 := by
      linear_combination s.2^2*he-he₁
    have hlt := mul_neg_of_neg_of_pos hz (sq_pos_of_pos hp)
    have hlt' := mul_neg_of_neg_of_pos hlt (sq_pos_of_pos ht)
    linarith
  have he : s.2=t.2 := by nlinarith [sq_nonneg (s.2-t.2)]
  have hs₁ := congrArg Prod.snd hs
  have ht₁ := congrArg Prod.snd hvalid
  change s.1*s.2+s.2*s.1-w*s.2*s.2 = -2 at hs₁
  change t.1*t.2+t.2*t.1-w*t.2*t.2 = -2 at ht₁
  rw [he] at hs₁
  apply Prod.ext _ he
  apply (mul_right_inj' ht.ne').mp
  linear_combination (hs₁-ht₁)/2

abbrev FiberPoint := Pair × Pair

def special (u b : ℝ) : FiberPoint := ((-2*u,u^2+b^2),0)

def surface (d u b : ℝ) : Set FiberPoint :=
  {p | mul p.1.1 p.1.2 p.2 p.2 =
    mul p.1.1 p.1.2 (mul p.1.1 p.1.2 (remainder p.1.1 p.1.2 u b)
      (remainder p.1.1 p.1.2 u b)) (2*d,-2)}

noncomputable def point (d u b : ℝ) (s : Pair) : FiberPoint :=
  let base := parameterBase d s.2 s.1
  (base, mul base.1 base.2 (remainder base.1 base.2 u b) s)

theorem point_mem (d u b : ℝ) (s : Pair) (hs : s.2 ≠ 0) : point d u b s ∈ surface d u b := by
  simp only [surface,Set.mem_ofPred_eq,point]
  rw [square_rearrange, square_parameter d s.2 s.1 hs]

theorem point_special (d u b : ℝ) (s : Pair)
    (hs : mul (-2*u) (u^2+b^2) s s=(2*d,-2)) : point d u b s=special u b := by
  obtain ⟨_,he⟩ := recover_parameter (-2*u) (u^2+b^2) d s hs
  unfold point special
  dsimp only
  rw [he]
  have hh : remainder (-2*u) (u^2+b^2) u b = 0 := by
    apply Prod.ext <;> simp [remainder]
  rw [hh]
  simp [mul]

theorem point_surj (d u b : ℝ) (hb : b ≠ 0) (p : FiberPoint) (hp : p ∈ surface d u b) :
    ∃ s : Pair, s.2 ≠ 0 ∧ point d u b s=p := by
  rcases p with ⟨⟨w,z⟩,q⟩
  by_cases he : (w,z)=(-2*u,u^2+b^2)
  · have hw := congrArg Prod.fst he
    have hz := congrArg Prod.snd he
    change w = _ at hw
    change z = _ at hz
    subst w
    subst z
    have hh : remainder (-2*u) (u^2+b^2) u b = 0 := by
      apply Prod.ext <;> simp [remainder]
    simp only [surface,Set.mem_ofPred_eq,hh] at hp
    have hq : q=0 := square_zero_at_special u b hb q (by simpa [mul] using hp)
    have hΔ : (-2*u)^2-4*(u^2+b^2)<0 := by nlinarith [sq_pos_of_ne_zero hb]
    let s := positiveSection (-2*u) (u^2+b^2) d
    have hs := positiveSection_valid (-2*u) (u^2+b^2) d hΔ
    exact ⟨s,hs.1.ne',by rw [hq]; exact point_special d u b s hs.2⟩
  · obtain ⟨s,hs,hss⟩ := (quotient_fiber_equiv w z d u b hb he q).mp hp
    obtain ⟨hA,hbase⟩ := recover_parameter w z d s hss
    refine ⟨s,hA,?_⟩
    unfold point
    dsimp only
    rw [hbase,hs]

theorem point_inj_away (d u b : ℝ) (hb : b ≠ 0) (s t : Pair)
    (hbase : parameterBase d s.2 s.1 ≠ (-2*u,u^2+b^2))
    (he : point d u b s=point d u b t) : s=t := by
  unfold point at he
  dsimp only at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  let w := (parameterBase d s.2 s.1).1
  let z := (parameterBase d s.2 s.1).2
  change parameterBase d s.2 s.1 = parameterBase d t.2 t.1 at h₁
  change mul w z (remainder w z u b) s =
    mul (parameterBase d t.2 t.1).1 (parameterBase d t.2 t.1).2
      (remainder (parameterBase d t.2 t.1).1 (parameterBase d t.2 t.1).2 u b) t at h₂
  rw [← h₁] at h₂
  apply cancel_remainder w z (remainder w z u b)
    (norm_remainder_ne_zero _ _ u b hb hbase)
  exact h₂

theorem neg_square (w z : ℝ) (s : Pair) :
    mul w z (-s) (-s)=mul w z s s := by
  apply Prod.ext <;> simp [mul]

theorem two_at_special (d u b : ℝ) (hb : b ≠ 0) (s : Pair)
    (hs : s.2 ≠ 0) (he : point d u b s=special u b) :
    s = positiveSection (-2*u) (u^2+b^2) d ∨
      s = -positiveSection (-2*u) (u^2+b^2) d := by
  have hΔ : (-2*u)^2-4*(u^2+b^2)<0 := by nlinarith [sq_pos_of_ne_zero hb]
  have hbase := congrArg Prod.fst he
  change parameterBase d s.2 s.1 = _ at hbase
  have hsq := square_parameter d s.2 s.1 hs
  rw [hbase] at hsq
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · right
    have he' := positive_section_unique _ _ d hΔ (-s) (by change 0 < -s.2; linarith)
      (by rw [neg_square]; exact hsq)
    simpa only [neg_neg] using congrArg Neg.neg he'
  · exact Or.inl (positive_section_unique _ _ d hΔ s hpos hsq)


open Set
abbrev Plane := ℝ × ℝ
def firstAxis : Set (Plane × Plane) := {p | p.2 = 0}
def secondAxis : Set (Plane × Plane) := {p | p.1 = 0}
def axes : Set (Plane × Plane) := firstAxis ∪ secondAxis

noncomputable def wedgeMap {Y : Type*} (left right : Plane → Y) (x : Plane × Plane) : Y :=
  if x.2=0 then left x.1 else right x.2

theorem wedgeMap_continuousOn {Y : Type*} [TopologicalSpace Y]
    (left right : Plane → Y) (hleft : Continuous left) (hright : Continuous right)
    (hzero : left 0=right 0) : ContinuousOn (wedgeMap left right) axes := by
  have h₁ : IsClosed firstAxis := isClosed_eq continuous_snd continuous_const
  have h₂ : IsClosed secondAxis := isClosed_eq continuous_fst continuous_const
  unfold axes
  rw [continuousOn_union_iff_of_isClosed h₁ h₂]
  constructor
  · apply (hleft.comp continuous_fst).continuousOn.congr
    intro x hx
    change x.2=0 at hx
    simp [wedgeMap,hx]
  · apply (hright.comp continuous_snd).continuousOn.congr
    intro x hx
    change x.1=0 at hx
    by_cases hz : x.2=0
    · simp [wedgeMap,hx,hz,hzero]
    · simp [wedgeMap,hz]


noncomputable def chart (complexOnly : Bool) (d : ℝ) (s : Pair) : Pair :=
  (Real.log s.2, if complexOnly then Real.log (-(s.2*s.1+d*s.2^2+1/2)) else s.1)

noncomputable def unchart (complexOnly : Bool) (d : ℝ) (x : Pair) : Pair :=
  let a := Real.exp x.1
  (if complexOnly then (-Real.exp x.2-d*a^2-1/2)/a else x.2,a)

def inChart (complexOnly : Bool) (d : ℝ) (s : Pair) : Prop :=
  0<s.2 ∧ (complexOnly=true → s.2*s.1+d*s.2^2+1/2<0)

theorem unchart_mem (complexOnly : Bool) (d : ℝ) (x : Pair) :
    inChart complexOnly d (unchart complexOnly d x) := by
  refine ⟨Real.exp_pos _,?_⟩
  intro h
  subst complexOnly
  simp only [unchart,ite_true]
  have he : Real.exp x.1≠0 := (Real.exp_pos _).ne'
  rw [mul_div_cancel₀ _ he]
  linarith [Real.exp_pos x.2]

theorem chart_unchart (complexOnly : Bool) (d : ℝ) (x : Pair) :
    chart complexOnly d (unchart complexOnly d x)=x := by
  have hp := Real.exp_pos x.1
  apply Prod.ext
  · simp [chart,unchart]
  · cases complexOnly
    · simp [chart,unchart]
    · simp only [chart,unchart,ite_true]
      rw [mul_div_cancel₀ _ hp.ne']
      rw [show -(-Real.exp x.2-d*(Real.exp x.1)^2-1/2+d*(Real.exp x.1)^2+1/2) =
        Real.exp x.2 by ring, Real.log_exp]

theorem unchart_chart (complexOnly : Bool) (d : ℝ) (s : Pair) (hs : inChart complexOnly d s) :
    unchart complexOnly d (chart complexOnly d s)=s := by
  apply Prod.ext
  · cases complexOnly
    · simp [chart,unchart]
    · have h := hs.2 rfl
      simp only [chart,unchart,ite_true,Real.exp_log hs.1,Real.exp_log (neg_pos.mpr h)]
      apply (div_eq_iff hs.1.ne').2
      ring
  · simp [chart,unchart,Real.exp_log hs.1]

theorem unchart_cont (complexOnly : Bool) (d : ℝ) : Continuous (unchart complexOnly d) := by
  cases complexOnly
  · change Continuous (fun x : Pair => (x.2, Real.exp x.1))
    fun_prop
  · unfold unchart
    simp only [ite_true]
    apply Continuous.prodMk
    · exact Continuous.div (by fun_prop) (by fun_prop) fun x => (Real.exp_pos x.1).ne'
    · fun_prop

theorem chart_contAt (complexOnly : Bool) (d : ℝ) (s : Pair) (hs : inChart complexOnly d s) :
    ContinuousAt (chart complexOnly d) s := by
  unfold chart
  apply ContinuousAt.prodMk
  · exact continuousAt_snd.log hs.1.ne'
  · cases complexOnly
    · simpa using (continuousAt_fst : ContinuousAt (fun p : Pair => p.1) s)
    · simp only [ite_true]
      apply ContinuousAt.log
      · fun_prop
      · exact (neg_pos.mpr (hs.2 rfl)).ne'

open Set Filter
open scoped Topology

def inRegion (complexOnly : Bool) (p : FiberPoint) : Prop :=
  complexOnly=true → p.1.1^2-4*p.1.2<0

def sheetSurface (complexOnly : Bool) (d u b : ℝ) : Set FiberPoint :=
  {p | p ∈ surface d u b ∧ inRegion complexOnly p}

noncomputable def center (d u b : ℝ) : Pair := positiveSection (-2*u) (u^2+b^2) d

theorem center_pos (d u b : ℝ) (hb : b≠0) : 0<(center d u b).2 :=
  (positiveSection_valid _ _ d (by nlinarith [sq_pos_of_ne_zero hb])).1

theorem center_sq (d u b : ℝ) (hb : b≠0) :
    mul (-2*u) (u^2+b^2) (center d u b) (center d u b) = (2*d,-2) :=
  (positiveSection_valid _ _ d (by nlinarith [sq_pos_of_ne_zero hb])).2

theorem parameter_neg (d : ℝ) (s : Pair) :
    parameterBase d (-s).2 (-s).1 = parameterBase d s.2 s.1 := by
  apply Prod.ext <;> simp [parameterBase]

theorem chart_iff_region (flag : Bool) (d u b : ℝ) (s : Pair) (hs : 0<s.2) :
    inChart flag d s ↔ inRegion flag (point d u b s) := by
  simp only [inChart,inRegion,hs,true_and,point]
  rw [parameter_discr d s.2 s.1 hs.ne']
  have hh : 0<s.2^4 := pow_pos hs _
  constructor
  · intro h hz
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (h hz)) hh
  · intro h hz
    have he := (div_lt_iff₀ hh).mp (h hz)
    linarith

theorem center_dom (flag : Bool) (d u b : ℝ) (hb : b≠0) : inChart flag d (center d u b) := by
  apply (chart_iff_region flag d u b _ (center_pos d u b hb)).mpr
  rw [point_special d u b _ (center_sq d u b hb)]
  intro _
  dsimp [special]
  nlinarith [sq_pos_of_ne_zero hb]

noncomputable def decode (flag : Bool) (d u b : ℝ) (x : Pair) : Pair :=
  unchart flag d (x+chart flag d (center d u b))

noncomputable def encode (flag : Bool) (d u b : ℝ) (s : Pair) : Pair :=
  chart flag d s-chart flag d (center d u b)

theorem encode_decode (flag : Bool) (d u b : ℝ) (x : Pair) :
    encode flag d u b (decode flag d u b x)=x := by
  simp [encode,decode,chart_unchart]

theorem decode_encode (flag : Bool) (d u b : ℝ) (s : Pair) (hs : inChart flag d s) :
    decode flag d u b (encode flag d u b s)=s := by
  simp [encode,decode,unchart_chart,hs]

theorem decode_zero (flag : Bool) (d u b : ℝ) (hb : b≠0) :
    decode flag d u b 0=center d u b := by
  simp [decode,unchart_chart,center_dom,hb]

theorem decode_dom (flag : Bool) (d u b : ℝ) (x : Pair) :
    inChart flag d (decode flag d u b x) := unchart_mem _ _ _

noncomputable def forward (flag : Bool) (d u b : ℝ) : Pair × Pair → FiberPoint :=
  wedgeMap (fun x => point d u b (decode flag d u b x))
    (fun x => point d u b (-decode flag d u b x))

theorem forward_contOn (flag : Bool) (d u b : ℝ) (hb : b≠0) :
    ContinuousOn (forward flag d u b) axes := by
  have hdec : Continuous (decode flag d u b) := (unchart_cont flag d).comp (continuous_id.add continuous_const)
  have hp : ∀ s : Pair, s.2≠0 → ContinuousAt (point d u b) s := by
    intro s hs
    unfold point parameterBase remainder mul
    dsimp only
    fun_prop (disch := positivity)
  apply wedgeMap_continuousOn
  · apply continuous_iff_continuousAt.mpr
    intro x
    exact (hp _ ((decode_dom flag d u b x).1.ne')).comp hdec.continuousAt
  · apply continuous_iff_continuousAt.mpr
    intro x
    have hz : (-decode flag d u b x).2≠0 := neg_ne_zero.mpr (decode_dom flag d u b x).1.ne'
    have hin : ContinuousAt (fun x : Pair => -decode flag d u b x) x := hdec.continuousAt.neg
    exact ContinuousAt.comp' (f := fun y : Pair => -decode flag d u b y) (hp _ hz) hin
  · rw [decode_zero flag d u b hb, point_special d u b _ (center_sq d u b hb)]
    rw [point_special d u b _ (by rw [neg_square]; exact center_sq d u b hb)]

theorem forward_mem (flag : Bool) (d u b : ℝ) (x : Pair × Pair) :
    forward flag d u b x ∈ sheetSurface flag d u b := by
  unfold forward wedgeMap
  split
  · have hs := decode_dom flag d u b x.1
    exact ⟨point_mem d u b _ hs.1.ne', (chart_iff_region flag d u b _ hs.1).mp hs⟩
  · have hs := decode_dom flag d u b x.2
    refine ⟨point_mem d u b _ (neg_ne_zero.mpr hs.1.ne'),?_⟩
    have hp := (chart_iff_region flag d u b _ hs.1).mp hs
    intro h
    specialize hp h
    let z := decode flag d u b x.2
    change (parameterBase d (-z).2 (-z).1).1^2 - 4*(parameterBase d (-z).2 (-z).1).2 < 0
    rw [parameter_neg]
    exact hp

noncomputable def quotientParam (u b : ℝ) (p : FiberPoint) : Pair :=
  let w := p.1.1
  let z := p.1.2
  mul w z (inv w z (remainder w z u b)) p.2

theorem quotientParam_point (d u b : ℝ) (hb : b≠0) (s : Pair)
    (hs : parameterBase d s.2 s.1 ≠ (-2*u,u^2+b^2)) :
    quotientParam u b (point d u b s) = s := by
  let w := (parameterBase d s.2 s.1).1
  let z := (parameterBase d s.2 s.1).2
  let g := remainder w z u b
  have hnorm := norm_remainder_ne_zero w z u b hb hs
  change mul w z (inv w z g) (mul w z g s) = s
  rw [← mul_assoc, mul_comm w z (inv w z g) g, mul_inv w z g hnorm, one_mul]

theorem parameter_ne_special (d u b : ℝ) (hb : b≠0) (p : FiberPoint) (hp : p ∈ surface d u b)
    (hn : p ≠ special u b) :
    p.1 ≠ (-2*u,u^2+b^2) := by
  intro he
  obtain ⟨s,hs,hp'⟩ := point_surj d u b hb p hp
  have hbase : parameterBase d s.2 s.1=(-2*u,u^2+b^2) := (congrArg Prod.fst hp').trans he
  have hsq := square_parameter d s.2 s.1 hs
  rw [hbase] at hsq
  exact hn (hp'.symm.trans (point_special d u b s hsq))

noncomputable def inverse (flag : Bool) (d u b : ℝ) (p : FiberPoint) : Pair × Pair :=
  if p=special u b then 0 else
    let s := quotientParam u b p
    if 0<s.2 then (encode flag d u b s,0) else (0,encode flag d u b (-s))

theorem inverse_mem (flag : Bool) (d u b : ℝ) (p : FiberPoint) :
    inverse flag d u b p ∈ axes := by
  unfold inverse axes firstAxis secondAxis
  split
  · simp
  · dsimp only
    split <;> simp

theorem backward_forward (flag : Bool) (d u b : ℝ) (hb : b≠0) (p : FiberPoint)
    (hp : p ∈ sheetSurface flag d u b) : forward flag d u b (inverse flag d u b p)=p := by
  by_cases he : p=special u b
  · rw [he, inverse, ite_eq_left rfl]
    simp only [forward,wedgeMap,Prod.snd_zero,Prod.fst_zero,ite_true]
    rw [decode_zero flag d u b hb]
    exact point_special d u b _ (center_sq d u b hb)
  have hne := parameter_ne_special d u b hb p hp.1 he
  obtain ⟨s,hs,hsP⟩ := point_surj d u b hb p hp.1
  have hbase : parameterBase d s.2 s.1 ≠ (-2*u,u^2+b^2) := by
    rw [show parameterBase d s.2 s.1=p.1 from congrArg Prod.fst hsP]
    exact hne
  have hpS : quotientParam u b p=s := hsP ▸ quotientParam_point d u b hb s hbase
  simp only [inverse,he,ite_false,hpS]
  by_cases hpos : 0<s.2
  · simp only [hpos,ite_true,forward,wedgeMap,Prod.snd_zero]
    have hdom := (chart_iff_region flag d u b s hpos).mpr (hsP.symm ▸ hp.2)
    rw [decode_encode flag d u b s hdom]
    exact hsP
  · have hneg : 0<(-s).2 := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hs)
    have hregion : inRegion flag (point d u b (-s)) := by
      intro hh
      have he' := hp.2 hh
      change (parameterBase d (-s).2 (-s).1).1^2-4*(parameterBase d (-s).2 (-s).1).2<0
      rw [parameter_neg]
      change (point d u b s).1.1^2-4*(point d u b s).1.2<0
      rwa [hsP]
    have hdom := (chart_iff_region flag d u b (-s) hneg).mpr hregion
    have hnz : encode flag d u b (-s)≠0 := by
      intro h
      have hz : -s=center d u b := by rw [← decode_encode flag d u b (-s) hdom,h,decode_zero _ _ _ _ hb]
      have he' : s=-center d u b := by simpa using congrArg Neg.neg hz
      apply he
      rw [← hsP,he']
      exact point_special d u b _ (by rw [neg_square]; exact center_sq d u b hb)
    simp only [hpos,ite_false,forward,wedgeMap,hnz]
    rw [decode_encode flag d u b (-s) hdom,neg_neg]
    exact hsP

theorem forward_backward (flag : Bool) (d u b : ℝ) (hb : b≠0) (x : Pair × Pair)
    (hx : x ∈ axes) : inverse flag d u b (forward flag d u b x)=x := by
  have hleft (r : Pair) :
      inverse flag d u b (point d u b (decode flag d u b r))=(r,0) := by
    let s := decode flag d u b r
    have hp := (decode_dom flag d u b r).1
    have hm := point_mem d u b s hp.ne'
    by_cases he : point d u b s=special u b
    · have hz : s=center d u b := by
        rcases two_at_special d u b hb s hp.ne' he with h | h
        · exact h
        · have hh := congrArg Prod.snd h
          change s.2 = -(center d u b).2 at hh
          linarith [center_pos d u b hb]
      have hr : r=0 := by
        have h := encode_decode flag d u b r
        rw [show decode flag d u b r=center d u b from hz] at h
        simpa [encode] using h.symm
      change inverse flag d u b (point d u b s) = _
      rw [inverse,ite_eq_left he,hr]
      rfl
    · have hne := parameter_ne_special d u b hb _ hm he
      have hq := quotientParam_point d u b hb s hne
      simp [inverse,he,hq,hp,s,encode_decode]
  have hright (r : Pair) :
      inverse flag d u b (point d u b (-decode flag d u b r))=(0,r) := by
    let s := decode flag d u b r
    have hp := (decode_dom flag d u b r).1
    have hn : (-s).2<0 := neg_neg_of_pos hp
    have hm := point_mem d u b (-s) hn.ne
    by_cases he : point d u b (-s)=special u b
    · have hz : s=center d u b := by
        rcases two_at_special d u b hb (-s) hn.ne he with h | h
        · have hh := congrArg Prod.snd h
          change -s.2 = (center d u b).2 at hh
          linarith [center_pos d u b hb]
        · simpa only [neg_neg, center] using congrArg Neg.neg h
      have hr : r=0 := by
        have h := encode_decode flag d u b r
        rw [show decode flag d u b r=center d u b from hz] at h
        simpa [encode] using h.symm
      change inverse flag d u b (point d u b (-s)) = _
      rw [inverse,ite_eq_left he,hr]
      rfl
    · have hne := parameter_ne_special d u b hb _ hm he
      have hq := quotientParam_point d u b hb (-s) hne
      change inverse flag d u b (point d u b (-s)) = _
      rw [inverse,ite_eq_right he,hq,ite_eq_right hn.not_gt,neg_neg]
      exact congrArg (fun y : Pair => ((0:Pair),y)) (encode_decode flag d u b r)
  by_cases h : x.2=0
  · have he : (x.1,0)=x := Prod.ext rfl h.symm
    unfold forward wedgeMap
    rw [ite_eq_left h, hleft, he]
  · have hx₁ : x.1=0 := hx.resolve_left h
    have he : (0,x.2)=x := Prod.ext hx₁.symm rfl
    unfold forward wedgeMap
    rw [ite_eq_right h, hright, he]

theorem quotientParam_contAt (u b : ℝ) (hb : b≠0) (p : FiberPoint)
    (hne : p.1 ≠ (-2*u,u^2+b^2)) : ContinuousAt (quotientParam u b) p := by
  have hnorm := norm_remainder_ne_zero p.1.1 p.1.2 u b hb hne
  unfold quotientParam mul inv
  dsimp only
  unfold norm remainder at hnorm ⊢
  fun_prop (disch := first | exact hnorm | positivity)

theorem neighborhood_section_cont (d u b : ℝ) (hb : b≠0) :
    ContinuousAt (fun p : FiberPoint => positiveSection p.1.1 p.1.2 d) (special u b) := by
  have hp : (-2*u)^2-4*(u^2+b^2)<0 := by nlinarith [sq_pos_of_ne_zero hb]
  let k := -2*u+2*d
  let h := Real.sqrt (k^2-((-2*u)^2-4*(u^2+b^2)))
  have hrad : 0<k^2-((-2*u)^2-4*(u^2+b^2)) := by linarith [sq_nonneg k]
  have hs : h^2=k^2-((-2*u)^2-4*(u^2+b^2)) := Real.sq_sqrt hrad.le
  have hh : 0<h := Real.sqrt_pos.2 hrad
  have hk : 0<k+h := by
    by_contra! he
    have hneg : h ≤ -k := by linarith
    nlinarith [mul_self_le_mul_self hh.le hneg]
  have ha : 0<Real.sqrt (2/(k+h)) := Real.sqrt_pos.2 (div_pos (by norm_num) hk)
  unfold positiveSection special
  dsimp only
  fun_prop (disch := first | exact hk.ne' | exact mul_ne_zero (by norm_num) ha.ne' | positivity)

noncomputable def localCoordinates (flag : Bool) (d u b : ℝ) (p : FiberPoint) : Pair :=
  encode flag d u b (positiveSection p.1.1 p.1.2 d)

theorem inverse_near_special (flag : Bool) (d u b : ℝ) (hb : b≠0) (p : FiberPoint)
    (hp : p ∈ surface d u b) (hΔ : p.1.1^2-4*p.1.2<0) :
    inverse flag d u b p = (localCoordinates flag d u b p,0) ∨
      inverse flag d u b p = (0,localCoordinates flag d u b p) := by
  by_cases he : p=special u b
  · subst p
    exact Or.inl (by simp [inverse,localCoordinates,special,encode,center]; rfl)
  have hne := parameter_ne_special d u b hb p hp he
  obtain ⟨s,hs,hsp⟩ := point_surj d u b hb p hp
  have hbase : parameterBase d s.2 s.1 = p.1 := congrArg Prod.fst hsp
  have hnot : parameterBase d s.2 s.1 ≠ (-2*u,u^2+b^2) := hbase ▸ hne
  have hq : quotientParam u b p=s := hsp ▸ quotientParam_point d u b hb s hnot
  have hsq := square_parameter d s.2 s.1 hs
  rw [hbase] at hsq
  unfold inverse
  rw [ite_eq_right he,hq]
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hsec := positive_section_unique _ _ d hΔ (-s) (neg_pos.mpr hneg)
      (by rw [neg_square]; exact hsq)
    exact Or.inr (by rw [ite_eq_right hneg.not_gt, hsec]; rfl)
  · have hsec := positive_section_unique _ _ d hΔ s hpos hsq
    exact Or.inl (by rw [ite_eq_left hpos,hsec]; rfl)

theorem localCoordinates_cont (flag : Bool) (d u b : ℝ) (hb : b≠0) :
    ContinuousAt (localCoordinates flag d u b) (special u b) := by
  let sec (x : FiberPoint) := positiveSection x.1.1 x.1.2 d
  have hsec : ContinuousAt sec (special u b) := neighborhood_section_cont d u b hb
  have hchart : ContinuousAt (chart flag d) (sec (special u b)) :=
    chart_contAt flag d (center d u b) (center_dom flag d u b hb)
  have hc : ContinuousAt (fun x : FiberPoint => chart flag d (sec x)) (special u b) :=
    hchart.comp' hsec
  change ContinuousAt (fun x : FiberPoint => chart flag d (sec x)-chart flag d (center d u b))
    (special u b)
  exact hc.sub continuousAt_const

theorem inverse_contOn (flag : Bool) (d u b : ℝ) (hb : b≠0) :
    ContinuousOn (inverse flag d u b) (sheetSurface flag d u b) := by
  intro p hp
  by_cases he : p=special u b
  · subst p
    let p₀ := special u b
    have hloc : ContinuousAt (localCoordinates flag d u b) p₀ :=
      localCoordinates_cont flag d u b hb
    have hloc₀ : localCoordinates flag d u b p₀ = 0 := by simp [localCoordinates,encode,p₀,special,center]
    have hinv₀ : inverse flag d u b p₀ = 0 := by simp [inverse,p₀]
    have hΔc : ContinuousAt (fun p : FiberPoint => p.1.1^2-4*p.1.2) p₀ := by fun_prop
    have hΔ : ∀ᶠ p in 𝓝 p₀, p.1.1^2-4*p.1.2<0 := by
      apply hΔc.eventually_lt continuousAt_const
      dsimp [p₀,special]
      nlinarith [sq_pos_of_ne_zero hb]
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    have ho := Metric.continuousAt_iff'.mp hloc ε hε
    filter_upwards [hΔ.filter_mono nhdsWithin_le_nhds, ho.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x hx hdist hmem
    rw [hloc₀] at hdist
    rw [hinv₀]
    rcases inverse_near_special flag d u b hb x hmem.1 hx with h | h
    · simpa [h,Prod.dist_eq,hε] using hdist
    · simpa [h,Prod.dist_eq,hε] using hdist
  · have hne := parameter_ne_special d u b hb p hp.1 he
    have hqc := quotientParam_contAt u b hb p hne
    have hnon : ∀ᶠ x in 𝓝 p, x≠special u b :=
      isClosed_singleton.isOpen_compl.mem_nhds he
    obtain ⟨s,hs,hsp⟩ := point_surj d u b hb p hp.1
    have hbase : parameterBase d s.2 s.1=p.1 := congrArg Prod.fst hsp
    have hnot : parameterBase d s.2 s.1 ≠ (-2*u,u^2+b^2) := hbase ▸ hne
    have hq : quotientParam u b p=s := hsp ▸ quotientParam_point d u b hb s hnot
    have hq2 := continuousAt_snd.comp hqc
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have hsg : ∀ᶠ x in 𝓝 p, (quotientParam u b x).2<0 :=
        hq2.eventually_lt continuousAt_const (by change (quotientParam u b p).2<0; rwa [hq])
      have hdom : inChart flag d (-s) := by
        apply (chart_iff_region flag d u b (-s) (neg_pos.mpr hneg)).mpr
        intro hf
        change (parameterBase d (-s).2 (-s).1).1^2-4*(parameterBase d (-s).2 (-s).1).2<0
        rw [parameter_neg,hbase]
        exact hp.2 hf
      have hc := chart_contAt flag d (-s) hdom
      have hcomp : ContinuousAt (fun x : FiberPoint => chart flag d (-(quotientParam u b x))) p :=
        ContinuousAt.comp' (f := fun x : FiberPoint => -(quotientParam u b x))
          (by simpa only [hq] using hc) hqc.neg
      have hh : ContinuousAt (fun x : FiberPoint => ((0:Pair), encode flag d u b (-(quotientParam u b x)))) p :=
        continuousAt_const.prodMk (hcomp.sub continuousAt_const)
      apply hh.congr_of_eventuallyEq
      filter_upwards [hnon,hsg] with x hns hn
      simp [inverse,hns,hn.not_gt]
    · have hsg : ∀ᶠ x in 𝓝 p, 0<(quotientParam u b x).2 :=
        continuousAt_const.eventually_lt hq2 (by change 0<(quotientParam u b p).2; rwa [hq])
      have hdom := (chart_iff_region flag d u b s hpos).mpr (hsp.symm ▸ hp.2)
      have hc := chart_contAt flag d s hdom
      have hcomp : ContinuousAt (fun x : FiberPoint => chart flag d (quotientParam u b x)) p :=
        ContinuousAt.comp' (by simpa only [hq] using hc) hqc
      have hh : ContinuousAt (fun x : FiberPoint => (encode flag d u b (quotientParam u b x),(0:Pair))) p :=
        (hcomp.sub continuousAt_const).prodMk continuousAt_const
      apply hh.congr_of_eventuallyEq
      filter_upwards [hnon,hsg] with x hns hn
      simp [inverse,hns,hn]

noncomputable def model_homeomorph (flag : Bool) (d u b : ℝ) (hb : b≠0) :
    axes ≃ₜ sheetSurface flag d u b where
  toFun x := ⟨forward flag d u b x.val,forward_mem flag d u b x.val⟩
  invFun x := ⟨inverse flag d u b x.val,inverse_mem flag d u b x.val⟩
  left_inv x := Subtype.ext (forward_backward flag d u b hb x.val x.property)
  right_inv x := Subtype.ext (backward_forward flag d u b hb x.val x.property)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp (forward_contOn flag d u b hb)).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp (inverse_contOn flag d u b hb)).subtype_mk _

open Polynomial

noncomputable def mat (w z : ℝ) (p : Pair) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.1,p.2;-z*p.2,p.1-w*p.2]

noncomputable def companion (w z : ℝ) := mat w z (0,1)

theorem mat_inj (w z : ℝ) : Function.Injective (mat w z) := by
  intro a b h
  exact Prod.ext (congrFun (congrFun h 0) 0) (congrFun (congrFun h 0) 1)

theorem mat_mul (w z : ℝ) (p q : Pair) : mat w z (mul w z p q)=mat w z p*mat w z q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,mul,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem mat_add (w z : ℝ) (p q : Pair) : mat w z (p+q)=mat w z p+mat w z q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> ring

theorem mat_sub (w z : ℝ) (p q : Pair) : mat w z (p-q)=mat w z p-mat w z q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> ring

theorem mat_scalar (w z a : ℝ) :
    mat w z (a,0) = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) a := by
  rw [Matrix.algebraMap_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,Matrix.diagonal]

theorem mat_step (w z : ℝ) (p : Pair) (a : ℝ) :
    mat w z (a-z*p.2,p.1-w*p.2) =
      mat w z p * companion w z + algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) a := by
  unfold companion
  rw [← mat_scalar w z a,← mat_mul,← mat_add]
  congr 1
  apply Prod.ext <;> simp [mul] <;> ring

noncomputable def quintic (a : Fin 5 → ℝ) : Polynomial ℝ :=
  (((((X+C (a 4))*X+C (a 3))*X+C (a 2))*X+C (a 1))*X+C (a 0))

def residue (a : Fin 5 → ℝ) (w z : ℝ) : Pair :=
  [a 4,a 3,a 2,a 1,a 0].foldl (fun r a => (a-z*r.2,r.1-w*r.2)) (1,0)

theorem quintic_residue (a : Fin 5 → ℝ) (w z : ℝ) :
    aeval (companion w z) (quintic a) = mat w z (residue a w z) := by
  let M := companion w z
  let f (r : Pair) (a : ℝ) : Pair := (a-z*r.2,r.1-w*r.2)
  have hstart : aeval M (1 : Polynomial ℝ)=mat w z (1,0) := by
    rw [mat_scalar,map_one,map_one]
  have hstep (p : Polynomial ℝ) (r : Pair) (a : ℝ) (h : aeval M p=mat w z r) :
      aeval M (p*X+C a)=mat w z (f r a) := by
    rw [map_add,map_mul,aeval_X,aeval_C,h]
    exact (mat_step w z r a).symm
  have h₄ := hstep 1 (1,0) (a 4) hstart
  rw [_root_.one_mul] at h₄
  exact hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _ h₄)))

theorem eval_linear (w z a b : ℝ) :
    aeval (companion w z) (C a + C b*X) = mat w z (a,b) := by
  simp only [map_add,map_mul,aeval_X,aeval_C]
  unfold companion
  rw [← mat_scalar w z a,← mat_scalar w z b,← mat_mul,← mat_add]
  congr 1
  simp [mul]

theorem eval_quadratic (w z u b : ℝ) :
    aeval (companion w z) ((X-C u)^2+C (b^2)) = mat w z (remainder w z u b) := by
  rw [map_add,map_pow,map_sub,aeval_X,aeval_C,aeval_C]
  unfold companion
  rw [← mat_scalar w z u,← mat_scalar w z (b^2),← mat_sub,pow_two,← mat_mul,← mat_add]
  congr 1
  apply Prod.ext <;> simp [mul,remainder] <;> ring

def modelPhase (p : ℝ × ℝ × ℝ × ℝ) : FiberPoint :=
  ((p.1,p.2.1),(p.2.2.1+p.1*p.2.2.2,p.2.2.2))

def physicalPhase (p : FiberPoint) : ℝ × ℝ × ℝ × ℝ :=
  (p.1.1,p.1.2,p.2.1-p.1.1*p.2.2,p.2.2)

noncomputable def phaseHomeomorph : (ℝ × ℝ × ℝ × ℝ) ≃ₜ FiberPoint where
  toFun := modelPhase
  invFun := physicalPhase
  left_inv := by intro p; simp [modelPhase,physicalPhase]
  right_inv := by intro p; simp [modelPhase,physicalPhase]
  continuous_toFun := by unfold modelPhase; fun_prop
  continuous_invFun := by unfold physicalPhase; fun_prop

noncomputable def physicalMomentum (a : Fin 5 → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : Pair :=
  let w := p.1
  let z := p.2.1
  let pw := p.2.2.1
  let pz := p.2.2.2
  let rem := residue a w z
  ((2*pw*pz+w*pz^2)/2+rem.2,
    (-(pw^2)-2*w*pw*pz+(z-w^2)*pz^2)/2-rem.1)

theorem fiber_model (a : Fin 5 → ℝ) (v : Pair) (d u b : ℝ)
    (hfactor : quintic a - (C v.1*X-C v.2) = ((X-C u)^2+C (b^2))^2*(X-C d))
    (p : ℝ × ℝ × ℝ × ℝ) :
    physicalMomentum a p=v ↔ modelPhase p ∈ surface d u b := by
  let w := p.1
  let z := p.2.1
  let rem := residue a w z
  let g := remainder w z u b
  have hlin : aeval (companion w z) (C v.1*X-C v.2) = mat w z (-v.2,v.1) := by
    rw [map_sub,map_mul,aeval_C,aeval_X,aeval_C]
    unfold companion
    rw [← mat_scalar w z v.1,← mat_scalar w z v.2,← mat_mul,← mat_sub]
    congr 1
    simp [mul]
  have hshift : aeval (companion w z) (X-C d) = mat w z (-d,1) := by
    rw [map_sub,aeval_X,aeval_C]
    unfold companion
    rw [← mat_scalar w z d,← mat_sub]
    congr 1
    simp
  have hmat := congrArg (fun p : Polynomial ℝ => aeval (companion w z) p) hfactor
  change aeval (companion w z) _ = aeval (companion w z) _ at hmat
  rw [map_sub,quintic_residue,hlin,map_mul,map_pow,eval_quadratic,hshift,pow_two,
    ← mat_sub,← mat_mul,← mat_mul] at hmat
  have hrem : rem - (-v.2,v.1) = mul w z (mul w z g g) (-d,1) :=
    mat_inj w z hmat
  have he : mul w z (mul w z g g) (2*d,-2) = (-(2*v.2)-2*rem.1,2*v.1-2*rem.2) := by
    have heq : mul w z (mul w z g g) (2*d,-2) =
        (-2:ℝ) • mul w z (mul w z g g) (-d,1) := by
      apply Prod.ext <;> simp [mul] <;> ring
    rw [heq,← hrem]
    apply Prod.ext <;> simp <;> ring
  change physicalMomentum a p=v ↔ _
  change _ ↔ mul w z (modelPhase p).2 (modelPhase p).2 = mul w z (mul w z g g) (2*d,-2)
  rw [he]
  constructor
  · intro hm
    have h₀ := congrArg Prod.fst hm
    have h₁ := congrArg Prod.snd hm
    apply Prod.ext <;> simp [modelPhase,mul]
    · dsimp [physicalMomentum] at h₁
      dsimp only [w,z,rem]
      linear_combination -2*h₁
    · dsimp [physicalMomentum] at h₀
      dsimp only [w,z,rem]
      linear_combination 2*h₀
  · intro hh
    have h₀ := congrArg Prod.fst hh
    have h₁ := congrArg Prod.snd hh
    dsimp [modelPhase,mul] at h₀ h₁
    apply Prod.ext <;> dsimp [physicalMomentum]
    · dsimp only [w,z,rem] at h₁
      linear_combination h₁ / 2
    · dsimp only [w,z,rem] at h₀
      linear_combination -h₀ / 2

end KdVFiber


namespace KdVFiber

open Polynomial

private theorem horner_eq (a : Fin 5 → ℝ) :
    quintic a = KdV.quintic (a 4) (a 3) (a 2) (a 1) (a 0) := by
  unfold quintic KdV.quintic
  ring

theorem momentum_eq_tuple (a : Fin 5 → ℝ) :
    physicalMomentum a = KdV.tuple (quintic a) := by
  let c := KdV.quintic (a 4) (a 3) (a 2) (a 1) (a 0)
  have hcoeff : c.coeff 0 = a 0 ∧ c.coeff 1 = a 1 ∧ c.coeff 2 = a 2 ∧
      c.coeff 3=a 3 ∧ c.coeff 4=a 4 := by
    norm_num [c,KdV.quintic,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X]
  obtain ⟨e0,e1,e2,e3,e4⟩ := hcoeff
  rw [horner_eq a]
  change physicalMomentum a = KdV.tuple c
  funext x
  unfold physicalMomentum KdV.tuple KdVMomentum.momentum KdVMomentum.reduced
  rw [e0,e1,e2,e3,e4]
  apply Prod.ext
  · change (2*x.2.2.1*x.2.2.2+x.1*x.2.2.2^2)/2+(residue a x.1 x.2.1).2 =
      (2*x.2.2.1*x.2.2.2+x.1*x.2.2.2^2)/2+
        (x.1^4-3*x.1^2*x.2.1+x.2.1^2+a 4*(-x.1^3+2*x.1*x.2.1)+
          a 3*(x.1^2-x.2.1)-a 2*x.1+a 1)
    simp [residue]
    ring
  · change (-(x.2.2.1^2)-2*x.1*x.2.2.1*x.2.2.2+(x.2.1-x.1^2)*x.2.2.2^2)/2-
      (residue a x.1 x.2.1).1 =
      (-(x.2.2.1^2)-2*x.1*x.2.2.1*x.2.2.2+(x.2.1-x.1^2)*x.2.2.2^2)/2-
        (x.1^3*x.2.1-2*x.1*x.2.1^2+a 4*(-x.1^2*x.2.1+x.2.1^2)+
          a 3*x.1*x.2.1-a 2*x.2.1+a 0)
    simp [residue]
    ring

theorem critical_factor (a : Fin 5 → ℝ) (p₀ : KdV.Tuple)
    (hΔ : p₀.1^2-4*p₀.2.1<0) (hcrit : ¬Function.Surjective (fderiv ℝ (physicalMomentum a) p₀)) :
    ∃ d u b : ℝ, b≠0 ∧
      quintic a - (C (physicalMomentum a p₀).1*X-C (physicalMomentum a p₀).2) =
        ((X-C u)^2+C (b^2))^2*(X-C d) := by
  have hm : (quintic a).Monic := by rw [horner_eq]; exact KdV.quintic_monic ..
  have hd : (quintic a).natDegree=5 := by rw [horner_eq]; exact KdV.quintic_degree ..
  rw [momentum_eq_tuple] at hcrit ⊢
  obtain ⟨r,hr,he,hder⟩ := KdV.tuple_multiple _ hm hd p₀ hΔ hcrit
  obtain ⟨d,hd⟩ := KdV.affine_factor _ hm hd _ _ r hr.ne' he hder
  exact ⟨d,r.re,r.im,hr.ne',hd⟩

def targetSet (flag : Bool) (a : Fin 5 → ℝ) (v : Pair) : Set KdV.Tuple :=
  {p | physicalMomentum a p=v ∧ (flag=true → p.1^2-4*p.2.1<0)}

noncomputable def fiber_homeomorph (flag : Bool) (a : Fin 5 → ℝ) (v : Pair) (d u b : ℝ)
    (hb : b≠0)
    (hfactor : quintic a - (C v.1*X-C v.2) = ((X-C u)^2+C (b^2))^2*(X-C d)) :
    targetSet flag a v ≃ₜ axes := by
  have hiff (p : KdV.Tuple) : p ∈ targetSet flag a v ↔
      phaseHomeomorph p ∈ sheetSurface flag d u b := by
    change (physicalMomentum a p=v ∧ (flag=true → p.1^2-4*p.2.1<0)) ↔
      (modelPhase p ∈ surface d u b ∧ (flag=true → p.1^2-4*p.2.1<0))
    rw [fiber_model a v d u b hfactor p]
  exact (phaseHomeomorph.subtype hiff).trans (model_homeomorph flag d u b hb).symm

theorem regular_case (a : Fin 5 → ℝ)
    (hroots : ∃ f : Fin 5 → ℝ, StrictMono f ∧
      ∀ i, (quintic a).eval (f i)=0) (p : KdV.Tuple) (hp : p.1^2-4*p.2.1<0) :
    Function.Surjective (fderiv ℝ (physicalMomentum a) p) := by
  obtain ⟨f,hmono,hroot⟩ := hroots
  have hreal := KdV.two_second_derivative_roots (quintic a)
    (hmono (by decide : (0:Fin 5)<1)) (hmono (by decide : (1:Fin 5)<2))
    (hmono (by decide : (2:Fin 5)<3)) (hroot 0) (hroot 1) (hroot 2) (hroot 3)
  have hm : (quintic a).Monic := by rw [horner_eq]; exact KdV.quintic_monic ..
  have hd : (quintic a).natDegree=5 := by rw [horner_eq]; exact KdV.quintic_degree ..
  rw [momentum_eq_tuple]
  exact KdV.tuple_regular _ hm hd hreal p hp

end KdVFiber
