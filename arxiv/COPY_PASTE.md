# arXiv copy-paste sheet

Use these values in the arXiv web form. The canonical source is each
`metadata.txt`; the fields below are copied from those files. Each `.zip`
contains only the `.tex` and matches the source in its folder. Verified page
counts: 6, 6, and 5.

Before starting: log in as `xiaoshaoning`, verify the account email, check
whether `math.AG` needs an endorsement, and choose **CC BY 4.0** (arXiv
licenses are irrevocable).

The account can submit **2 new papers per calendar month**. Recommended split:
use this month's two slots for sections 1 and 2; submit section 3 next month,
after paper 1 is public.

## 1. Supersingular case

Upload: `arxiv/supersingular.zip` (7 pages)

**Title**

```
The supersingular case for height-one elliptic surfaces
```

**Author**

```
Xiao, Shaoning
```

**Abstract**

```
Let k be a finite field of characteristic p, let C/k be a smooth projective genus-one curve,
and let X -> C be a minimal smooth projective elliptic surface with a section and deg((R^1 pi_*
O_X)^vee)=1. We show that if the formal Brauer group of X has infinite height, then the geometric
Picard number of X is maximal, rho(X)=b_2=14; consequently X satisfies the Tate conjecture for
divisors over k. The argument is Artin's proof for elliptic supersingular K3 surfaces,
transported to the case p_g=q=1. The transport needs four checks -- the Kummer step, the
homogeneous spaces, the bounded-multisection lemma, and the closedness of the supersingular
locus -- none of which uses the triviality of the canonical bundle or q=0. The result holds in
every characteristic, in particular for p=2,3, where the Tate conjecture for these surfaces was
previously open. Combined with the equivalence of Kato-Trihan, it removes the supersingular
half of the remaining small-characteristic cases of the Birch and Swinnerton-Dyer conjecture
over function fields.
```

**Comments**

```
7 pages. Companion to the finite-height note; together they cover all heights at p=2,3.
```

**Primary category / cross-list**

```
math.AG / math.NT
```

**MSC**

```
14J27, 14G17, 14J28, 11G40
```

**License**

```
CC BY 4.0
```

## 2. Exceptional cases at p = 5, 7

Upload: `arxiv/tate_genus_one.zip` (6 pages)

**Title**

```
The supersingular locus is large enough: the three exceptional cases of the Tate conjecture for surfaces of geometric genus one
```

**Author**

```
Xiao, Shaoning
```

**Abstract**

```
Let k be a finite field of characteristic p in {5,7} and let X be a minimal smooth projective
elliptic surface over a genus-1 curve, of height one, whose j-invariant map is nonconstant and
inseparable. We show that the supersingular locus in the Weierstrass moduli containing X has
codimension at most 6. Combined with the reduction of Guo-Yang, this proves the Tate conjecture
for divisors on X; together with Guo-Yang's p >= 11 theorem, it shows that every height-one
elliptic curve over a genus-1 global function field of characteristic p >= 5 satisfies the
Birch and Swinnerton-Dyer conjecture.
```

**Comments**

```
6 pages; supplies the three cases left open for p=5,7 by Guo-Yang, whose theorem covers p>=11.
```

**Primary category / cross-list**

```
math.AG / math.NT
```

**MSC**

```
14J27, 14G17, 11G40
```

**License**

```
CC BY 4.0
```

## 3. Finite-height case at p = 2, 3

Upload: `arxiv/finite_height.zip` (5 pages)

**Title**

```
The finite-height case at characteristic two and three
```

**Author**

```
Xiao, Shaoning
```

**Abstract**

```
Let k be a finite field of characteristic p in {2,3}, let C/k be a smooth projective genus-one
curve, and let X -> C be a minimal smooth projective elliptic surface with a section and
deg((R^1 pi_* O_X)^vee)=1, of finite formal Brauer height. We assemble the CM-lifting method of Ito-
Ito-Koshikawa with the classical Lefschetz (1,1) theorem to prove that X satisfies the Tate
conjecture for divisors over k. The only external input is a port of the IIK lifting theorem
from K3 surfaces to the case p_g=q=1, whose K3-specific ingredients we isolate and show to be
replaceable. Together with the supersingular companion note, this covers all heights at p=2,3
(conditionally on the port).
```

**Comments**

```
5 pages. Companion to the supersingular note; conditional on a port of the Ito-Ito-Koshikawa lifting theorem to p_g=q=1.
```

**Primary category / cross-list**

```
math.AG / math.NT
```

**MSC**

```
14J27, 14G17, 14J28, 11G40
```

**License**

```
CC BY 4.0
```

## After submitting

Record each arXiv identifier and add it to the **Status** section of the
repository README. Then commit and push.
