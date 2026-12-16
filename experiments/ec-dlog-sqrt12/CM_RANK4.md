# Rank-four reduction to Zhang's sphere evaluator

AI-assisted proposal for review by Panu Horsmalahti ([source](https://github.com/panuhorsmalahti/ecdlp-cm-lhalf-improvements/tree/7ef2c06), MIT, copyright 2026 Panu Horsmalahti). It uses [Zhang v1](https://github.com/kzoacn/math/releases/tag/ec-dlog-sqrt12-v1), specifically the component arguments in `hexagon-source.zip`. The final statement of Theorem 1.2 alone would not imply this result. The source filenames below identify exactly which arguments are imported. We assume their correctness, including the numerical error analysis and single-tape simulation. No independent proof of those results or implementation of the analytic evaluator is claimed.

## Related work and priority

Raullen Chai and Xinxin Fan [describe the same core CM idea](https://github.com/raullenchai/open-research/blob/main/secp256k1-lhalf/paper/secp256k1_lhalf_short_note.pdf). The [earliest version I found](https://github.com/raullenchai/open-research/blob/48bc2113690b76d8c83e9da44a8091b5ab44fcdf/secp256k1-lhalf/paper/secp256k1_lhalf_short_note.pdf) has a [Git commit timestamp](https://github.com/raullenchai/open-research/commit/48bc2113690b76d8c83e9da44a8091b5ab44fcdf) of **16 December 2026, 04:58:22 UTC**, earlier than [my first repository commit](https://github.com/panuhorsmalahti/ecdlp-cm-lhalf-improvements/commit/d0ed40e) at **15:54:59 UTC** that day. These timestamps document the repository history, not private discovery dates.

Both constructions express Frobenius minus identity using two CM coefficients of size O(√p), apply net covariance on the smooth curve and shorten the quotient chain to target the same √6 constant. **I make no priority claim for that improvement.** The contribution offered for review here is an explicit signed Ward telescope, a rank-four evaluation and regularization argument, and a detailed check of the downstream cost assumptions.

## Proposed gate

For ordinary $`j=0`$ use $`\phi(x,y)=(\beta x,y)`$ with $`\beta`$ of order three. For ordinary $`j=1728`$ use $`\phi(x,y)=(-x,\beta y)`$ with $`\beta^2=-1`$. On each pair of indices the respective actions are $`J(u,v)=(-v,u-v)`$ and $`J(u,v)=(-v,u)`$. Use columns $`(P,\phi P)`$ for order and append $`(Q,\phi Q)`$ for search. Keep the scalar indices $`(i,0)`$ and $`(i,0,-1,0)`$.

Write the matrix of Frobenius minus identity as $`T=(A-1)I+BJ`$. Form prefixes $`T_0=0,\ldots,T_t=T`$ by splitting each nonzero even magnitude digit into its predecessor and one, restoring signs and multiplying by its place value. Each difference is $`d_h I`$ or $`d_h J`$ with $`d_h`$ signed and odd. Let $`p_j=W_{T_jv+e}^2`$, $`e=e_1`$, and let $`\Gamma_h`$ equal one for a scalar step and $`M_J(d_hv)`$ for a $`J`$ step, with $`M_J`$ defined in Section 2 below. The proposed weight is

```math
\sum_{h=0}^{t-1}\operatorname{sgn}(d_h)\Gamma_h C_{|d_h|,v}
 W_{(T_{h+1}+T_h)v+2e}
 \prod_{\substack{0\le j\le t\\ j\ne h,h+1}}p_j.
```

Indeed, for $`q_j=W_{T_jv+2e}W_{T_jv}`$ the Ward identity gives
$`q_{h+1}p_h-q_hp_{h+1}=W_{(T_{h+1}-T_h)v}W_{(T_{h+1}+T_h)v+2e}`$.
Multiplying by the other $`p_j`$ and summing leaves $`q_t\prod_{0<j<t}p_j`$ since $`q_0=0,p_0=1`$. Extracting $`W_v`$ gives the displayed weight, with the sign from oddness of the net. For $`|d_h|=bY^j`$ expand $`C_{|d_h|,v}=C_{b,Y^jv}\prod_{\ell<j}C_{Y,Y^\ell v}`$ with the product starting at zero.

## Statement and parameters

Take the ordinary prime-field families and paired columns of [the note, Sections 2–3](https://github.com/panuhorsmalahti/ecdlp-cm-lhalf-improvements/blob/7ef2c06/NOTE.md). Use the odd block after the primary reductions in `search.tex`. Write $`R`$ for the scalar radix called $`B`$ there, $`A,B`$ for the CM coefficients, $`Y=R^g`$, $`n=3+\lceil\log_2 p\rceil`$, and $`D_*=2^{O(\sqrt n)}`$ for a bound whose implicit constant may change. Use the linked note's Section 4 choice of $`a,d,g`$. Assume the net identities of `nets.tex` on admissible tuples, meaning affine columns with nonzero ordinates and pairwise distinct abscissas in our short model.

Subject to the cited component results, the order and least-logarithm queries, including absence, have the following single-tape bounds on these families.

```math
T\le D_*(Y^{10}+Y^6 n^{d/4}),\qquad S\le D_*Y^2.
```

The parameter here is field bit length. The statement concerns the leading asymptotic upper bound. It gives no practical resource estimate.

## 1. Fixed indices in the initial net

For any **fixed** rank $`s_0`$ (here two or four), let $`e=e_1`$ and assume $`2P\ne O`$. For the parity vector $`c=v\bmod 2\in\{0,1\}^{s_0}`$ try $`b=c`$ and then $`b=c+2e`$. Both are bounded. At most one has $`W_b=0`$ by the zero-set lemma, since the two represented points differ by $`2P`$. Use the first nonzero value, computed with the confluent determinant of `nets.tex`. This also handles the all-even class. Put $`u=(v+b)/2,\ w=(v-b)/2`$. The Ward identity with third argument $`e`$ gives

```math
W_v=\frac{W_{u+e}W_{u-e}W_w^2-W_{w+e}W_{w-e}W_u^2}{W_b}.
```

In particular no recursive child is a denominator. For $`\|v\|_\infty\le 6`$ evaluate directly, including zero. Otherwise the child norm is at most $`\|v\|_\infty/2+5/2<\|v\|_\infty`$. At depth $`j`$ each descendant is within distance $`5(1-2^{-j})`$ of $`v/2^j`$ in maximum norm. There are at most $`11^{s_0}`$ possible indices per level and $`O(\log(2+\|v\|_\infty))`$ levels. Memoize by index. The determinants have bounded size and the field operations, index arithmetic and even sequential cache scans take polynomial bit time in the input and index lengths. This replaces the rank-two paragraph of `search.tex`. We never apply this algorithm with growing rank.

## 2. Specialization and the value at a hit

For an admissible tuple and an integer column matrix $`U=(u_j)`$ giving another admissible tuple, Zhang's change law is

```math
W_{Uz}=\mathcal J_U(z)\widetilde W_z,\qquad
\mathcal J_U(z)=\prod_j W_{u_j}^{A_j(z)}
 \prod_{i<j}W_{u_i+u_j}^{z_i z_j}.
```

All bases are units by the two admissibility conditions. The sigma cancellation in `search.tex` works for any finite number of columns and specializes by regularity on this open set. For $`U=J`$ the new tuple is the image under $`\phi`$, hence admissible. Scaling the local parameter by $`\beta`$ gives the additional factor $`\beta^{1-D_z}`$ by the sigma normalization (equivalently homogeneity of the confluent determinant under $`(x,y)\mapsto(\beta^{-2}x,\beta^{-3}y)`$). Thus $`M_J(z)=\beta^{1-D_z}\mathcal J_J(z)`$, including $`M_J(0)=\beta`$. No quotient change law with first column $`Je`$ is needed.

Here is a local justification of cancellation in the proposed gate. Work over the algebraic closure, varying the independent input points on the paired locus $`E`$ or $`E^2`$, with the curve fixed. For nonzero $`v`$ the sum map $`F=R_v`$ is nonconstant because $`1,\phi`$ are integrally independent and we can vary a point with a nonzero coefficient pair. The map for $`Tv`$ is $`\alpha F`$ with $`\alpha=\pi_p-1`$. Both maps are generically away from the origin. Divide the telescoping identity in this locus's function field, using the signed quotient identities there.

At a hit let $`t`$ be a uniformizer at $`O`$. For either index $`z=v,Tv`$, the regular function $`X_z=x_1W_z^2-W_{z+e}W_{z-e}`$ is a unit there since the neighboring points are $`\pm P`$. Generically $`X_z=W_z^2 x(R_z)`$. Consequently

```math
\left(\frac{W_z}{t(R_z)}\right)^2
=\frac{X_z}{(t^2x)(R_z)}
```

is a local unit since $`x`$ has a double pole. The local ring is regular, hence integrally closed, so both the ratio and its inverse are regular. Now $`t(\alpha F)/t(F)`$ is a unit with value $`-1`$ by the differential of $`\alpha`$. This proves that $`W_{Tv}/W_v`$ is a unit even when $`F`$ is inseparable. Every prefix represents an endomorphism applied to $`F`$, so at a hit all shifted prefix points are $`P`$ and the final shifted point is $`2P`$. Off a hit the rational endpoint is zero and the denominator is nonzero. At the identically zero index evaluate the left side directly using $`C_{b,0}=b`$. It is $`W_{2e}((A-1)+B\beta)=-W_{2e}`$. These statements prove support without evaluating a numerical zero divided by zero.

## 3. Inputs, isolation and short columns

Use the point count, primary reductions and CRT of `search.tex`. To orient the CM basis deterministically from the trace $`t_0`$, take the positive integer square root of $`(4p-t_0^2)/3`$ in the Eisenstein case or $`p-(t_0/2)^2`$ in the Gaussian case for $`B`$. Recover $`A=(t_0+B)/2`$ or $`t_0/2`$ respectively. The two conjugate representations exchange the generator with its conjugate, so this choice fixes the generator via $`\beta=-A/B\bmod p`$. The norm equations show that this is a primitive third or fourth root respectively. The nonzero $`B`$ has magnitude less than $`p`$ for large $`p`$. Also $`Y<p`$ eventually. Bounded exceptions can be enumerated.

Scan multiples through $`8aR`$ as in Zhang. After this scan $`P`$ has order $`r>8aR`$. The pair $`P,\phi P`$ is admissible since $`\phi P=\pm P`$ would imply $`[3]P=O`$ or $`[2]P=O`$ by the minimal polynomial. For search one can replace $`Q`$ by $`Q'=Q+[c]P`$ and subtract $`c`$ from a recovered answer modulo $`r`$. Exclude $`Q'`$ in the kernels of $`\phi\pm1`$ and in $`\{\pm P,\pm\phi P,\pm\phi^{-1}P\}`$. The kernels together have size at most four by their norms (1 and 3, or 2 and 2), and include zero. Eleven consecutive choices suffice for large $`r`$. The odd block excludes nonzero two-torsion. Translation preserves absence. This handles collisions without assuming a generic fallback has the improved clock.

Support alone is used in the order and search isolation arguments of `search.tex`. The indices are still $`ie_1`$ and $`ie_1-e_3`$ with a single scalar $`i=C+\sum_{j<k_0}R^j x_j`$. The same shortest representation is unique on the decisive sphere. Extraction, checking and all centers cost at most $`D_*`$ queries and short operations outside the queries.

Write the unsigned magnitude of each CM coefficient of $`T`$ in radix $`Y`$ and restore its sign. The number of places is bounded by

```math
m=\max_{z\in\{A-1,B\}}\lceil\log_Y(1+|z|)\rceil
\le d/2+O(1).
```

There are at most $`4m`$ steps after splitting even digits. Each term has at most $`8m-1`$ ordinary factors counting squares twice and at most $`m`$ quotient factors. A prefix sum or sum of two prefixes has a signed expansion of length at most $`m`$ with coefficients bounded by $`2Y`$ before carries.

Use raw columns $`R^j e_k`$ for each original direction $`k`$ through the largest position in the convolution, keeping $`e_1`$ first. Expand the fixed center in ordinary radix $`R`$ digits, and add the scalar digit variables without carries. Their coefficients and their values on a sphere are bounded by $`D_*`$ by the center and norm bounds of `search.tex`. Multiplication by $`Y^\ell`$ shifts by $`g\ell`$ positions. Ordinary indices use convolution with the prefix digits and the fixed matrices $`I,J`$, so each coordinate is affine of size at most $`D_*Y`$. For the **arguments** in the quotient expansion only shifts occur, so their size is at most $`D_*`$. The multiplier $`b\le Y`$ stays outside that argument. The number of columns is $`s=O(4(a+gm+1))=O(\sqrt n)`$.

For column number $`j>1`$ add $`k_j e_1`$ with $`0\le k_j\le 2j-1`$, avoiding the identity and the previous points and their negatives. There are at most $`2j-1`$ forbidden values and the trials are distinct. Subtract $`\sum_{j>1}k_j z_j`$ from the first coordinate of each representation. This preserves affineness and increases the one-norm bound by at most a polynomial. All column and pair bases are now nonzero and computed in the **original** fixed rank by Section 1. Since $`Ue=e`$ and $`\mathcal J_U(e)=1`$, the product of its two neighboring multipliers equals $`\mathcal J_U(z)^2`$. The homogeneous definition of $`C`$ therefore gives

```math
C_{b,Uz}=\mathcal J_U(z)^{b^2-1}\widetilde C_{b,z}
```

even at zeros. Together with the sign and $`M_J(d_hv)`$ these are polynomially many fixed nonzero bases with integer quadratic exponents of polynomial bit length. This conversion takes place **before** degeneration. No CM relation is required of the moving columns.

## 4. Checking the downstream bounds

The following is a reduction to the source components, with all counts per term unless otherwise indicated. The literal $`4d-1`$ ordinary-factor cap in `search.tex` may increase by a constant. The following accounting shows where the actual count enters.

* **Degeneration** (`tate.tex`). The new list has $`s=O(\sqrt n)`$, $`h_0=O(d)`$, $`h_1\le m`$, $`H_W\le D_*Y`$ and $`H_C\le D_*`$. The net and quotient degree bounds give
  $`e_0=h_0 H_W^2+(H_C+2)^2\sum b_\nu^2\le D_*Y^2`$.
  Take $`K=\lceil\max(4Y^2,128s^2(e_0+1))\rceil\le D_*Y^2`$. The $`2^s`$ branch choices fit in $`D_*`$. External bases are field constants. They incur no clearing degree or variable theta angle.
* **Shells** (`shells.tex`). Ordinary factors need one angle with $`g`$ levels, and each quotient uses at most three angles with at most $`3g`$ levels in total. Thus the scalar digits, redundant digits and top variables have dimension $`O(a+g(h_0+3h_1))=O(\sqrt n)`$. The slope and sign choices cost at most $`(2g+4)^{h_1}\le D_*`$. The pairing at zero frequency still has the same weights because the new external factors depend only on scalar digits. One separated affine interval per quotient remains. All low coordinates at a given level share one shell, with at most $`2g`$ levels overall. The scalar sphere and common top ball add only two tables.
* **Lifting** (`lifting.tex`). Use the same lift for each unit in every representation. The cleared shell denominators have bit length at most $`D_*`$ by the shell bounds, so the modulus $`p^{1+v_p(D_{\rm w})}`$ also has at most $`D_*`$ bits. With the source digit bound $`C_{\rm dig}\le D_*`$, put $`J_0=C_{\rm dig}^2+1`$. Absorb each potentially large quadratic coefficient by powering its unit and its inverse **in the truncated series ring** before the shifts. There are polynomially many shifted pairs $`r_0`$. New constant bases add no explicit series exponent. The angle ranges still give $`E_*\le D_*Y^2`$. The node count is $`N=1+E_*+3Kr_0J_0\le D_*Y^2`$. This is eventually less than $`p-1`$, so distinct nonzero residues suffice. Node evaluation uses separate representatives for the two shifts, without inversion at a node.
* **Reconstruction** (`arithmetic.tex`). Total positive power at a node, including the node monomial after shifting, is bounded by three times the shifted-pair count times $`J_0`$, hence by $`D_*`$. Over the prime field the extension degree is one, so the integer reconstruction polynomial has degree zero. With $`s'`$ integer variables, $`h`$ tables, modulus $`M_0`$ and total power bound $`W`$, its absolute value is at most $`(2C_{\rm dig}+1)^{s'} M_0^{h+W}`$ with bit length $`\le D_*`$. Zero bases are handled before reduction. The skipped-prime bound from a nonzero coefficient of each representative is also $`\le D_*`$. The source trial-division and signed CRT procedure thus needs at most $`D_*`$ work and storage outside the sums, including its auxiliary choices.
* **Periods** (`arithmetic.tex`, frequency proposition). The low table lengths are $`\le R^2 n^{O(1)}`$ and the other two are $`\le D_*`$. For $`h\le 2g+2`$ the product of the periods is at most $`(8h)^h D_* (R^2 n^{O(1)})^{2g}\le D_*Y^4`$ since $`g=O(\sqrt{\log n})`$. The tables are stored separately and tuples streamed. The extra fixed powers create neither tables nor intervals. After auxiliary reduction the precision, quadratic coefficient lengths and logarithmic mass bounds meet the polynomial bounds of the frequency proposition.
* **Windows** (`windows.tex` and `gaussian.tex`). Write $`u\le h_1`$ for the actual interval count in the window theorem. The logarithm of the maximum interval length is $`O(X_n)`$ by the angle bounds. Its cost, including Gaussian calls, is at most

```math
2^{O(\sqrt n+u\log\log(n+4))}(1+X_n)^u n^{O(1)}
\le D_* n^{u/2}\le D_* n^{d/4}.
```

Here $`d\log\log(n+4)=O(\sqrt n)`$. The Gaussian dimension stays $`O(\sqrt n)`$ and local storage stays within $`D_*`$. The actual interval count is essential in this step. Using the original loose bound $`u\le d`$ would lose the improvement.

## 5. Clock and scope

Apply the arrays, node-input, node-work and locality arguments in `cost.tex`. All fixed-index work, shifts, checks and scalar searches outside node evaluation are covered by $`D_*`$ short operations apart from series and interpolation. The latter cost $`D_*(K^4+NK+N^3+K+N)\le D_*Y^8`$ operations with live arrays of $`D_*(K+N)`$ bits. A node receives the evaluated pairs, exponents, signs, interval tests and separate tables, all by value in $`D_*`$ bits. Processing one node needs no series-array lookups. Its work is bounded by $`D_*Y^4 n^{d/4}`$ with $`D_*`$ local bits. Across the $`D_*`$ queries, branches and groups there are at most $`D_*Y^2`$ nodes. Thus the two-zone scan charge for outer operations and the confined node computations are respectively

```math
D_*Y^8\cdot D_*Y^2,\qquad
D_*Y^2\cdot D_*Y^4 n^{d/4}\cdot D_*.
```

Their sum and maximum occupied length give the stated bounds. No outer-array scan is charged inside a local Gaussian call. Verification, primary components, CRT and bounded-size exceptions fit the outer allowance. Substitution of the linked note's parameters gives the proposed $`\sqrt6`$ upper constant. The argument relies on the stated upstream results, in particular their exact rounding and tape locality. Independent review of those results and this reduction remains necessary. An isogeny transfer also requires the separate hypotheses and costs of Section 7 of the note.

### Reproduction

From the repository root with Python 3.10 or newer, run

```sh
python3 -B experiments/ec-dlog-sqrt12/check_cm_rank4.py
```

This optional experiment imports the adjacent `check_net.py` and runs separately from the seven v1 checks. It compares all 16 parity classes with direct determinants at two signed offsets per field, exercises a vanishing nonzero parity representative, and checks column and quotient identities at hits and misses. A mixed-sign control over the field of order 229 gives zero with the sign and 186 without it.

```text
p=229: 32 determinant comparisons, 13 large indices, 243 column tests (27 hits)
p=43: 32 determinant comparisons, 13 large indices, 243 column tests (15 hits)
```

These finite checks do not test the analytical evaluator or establish a running-time bound.
