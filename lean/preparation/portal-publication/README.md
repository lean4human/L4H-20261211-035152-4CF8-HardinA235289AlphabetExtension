# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s alphabet-extension question for constant-stress arrays (OEIS A235289)

## Original statement

    For positive integers $n,k,i$, let $C_i(n,k)$ be the number of indexed $(n+1)\times(k+1)$ arrays with entries in $\{0,1,\ldots,i+2\}$ such that the absolute difference of the two diagonal sums in every contiguous $2\times2$ subarray is $2+2i$. More explicitly, writing the entries as $a_{r,c}$ with indices starting at zero, impose
    
    $$
    \left|a_{r,c}+a_{r+1,c+1}-a_{r,c+1}-a_{r+1,c}\right|=2+2i
    $$
    
    for every $0\le r<n$ and $0\le c<k$. The table in OEIS A235289 is $T(n,k)=C_1(n,k)$.
    
    Hardin reported the equality with $T(n,k)$ empirically for $i=1,2,3,4$ and asked implicitly whether it continues. Does
    
    $$
    C_i(n,k)=T(n,k)
    $$
    
    hold for every $n,k\ge1$ and every integer $i\ge5$?

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A235289 (entry credited 5 January 2014). The heading defines the table, OFFSET gives its starting indices, and the last line of COMMENTS reports the empirical alphabet comparison and ends with the parenthetical continuation question “(..?)”.

## Definitions and assumptions

    All three parameters are integers. The row and column indices of the table begin at one, so the arrays have at least two rows and two columns. Count every assignment of values to the indexed cells separately.
