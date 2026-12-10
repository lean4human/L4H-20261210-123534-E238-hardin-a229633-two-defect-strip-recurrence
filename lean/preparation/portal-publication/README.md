# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s empirical recurrence for OEIS A229633

## Original statement

    For each positive integer $n$, let $a(n)$ count the $n\times4$ arrays over $\{0,1,2\}$ that have exactly two bonds with equal endpoint labels. Read the array row by row, from left to right within each row. At every position, each label smaller than the one at that position must already have appeared. Is the following recurrence valid for every integer $n\ge10$?
    
    $$
    \begin{aligned}
    a(n)={}&21a(n-1)-159a(n-2)+511a(n-3)\\
          &-636a(n-4)+336a(n-5)-64a(n-6).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229633. The entry’s AUTHOR field is dated 27 September 2013. OEIS A229633, FORMULA (%F), first entry (“Empirical”, for n>9). NAME (%N) defines the array count, and OFFSET (%O) starts the sequence at 1. [OEIS A229633](https://oeis.org/A229633#:~:text=Empirical%3A%20a%28n%29%20%3D%2021%2Aa%28n%2D1%29%20%2D%20159%2Aa%28n%2D2%29%20%2B%20511%2Aa%28n%2D3%29%20%2D%20636%2Aa%28n%2D4%29%20%2B%20336%2Aa%28n%2D5%29%20%2D%2064%2Aa%28n%2D6%29%20for%20n%3E9.)

## Definitions and assumptions

    Rows have indices $0,\ldots,n-1$ and columns have indices $0,\ldots,3$. The bonds are exactly the following unordered pairs whenever both sites are in the array.
    
    $$
    \{(i,j),(i,j+1)\},\qquad
    \{(i,j),(i+1,j+1)\},\qquad
    \{(i,j+1),(i+1,j)\}.
    $$
