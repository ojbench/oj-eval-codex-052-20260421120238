// Problem 052 - 求导自动机
// Implementation: parse expressions over {x, sinx, cosx}, build fraction (poly/poly),
// perform operations without reduction, derive, and print in canonical format.

#include <bits/stdc++.h>
using namespace std;

struct Term { // a * x^b * sin^c * cos^d
    long long a; int b, c, d;
};

struct Poly {
    vector<Term> t;
    Poly() {}
    explicit Poly(int n) { t.resize(n); }
    static Poly from_const(long long v){ Poly p; if(v!=0) p.t.push_back({v,0,0,0}); return p; }
    void simplify(){
        // remove zero coeffs, combine like terms, sort
        vector<Term> v;
        v.reserve(t.size());
        for(auto &x:t) if(x.a!=0) v.push_back(x);
        // sort by exponents to combine
        sort(v.begin(), v.end(), [](const Term&x, const Term&y){
            if(x.b!=y.b) return x.b>y.b;
            if(x.c!=y.c) return x.c>y.c;
            if(x.d!=y.d) return x.d>y.d;
            return x.a>y.a; // stable-ish
        });
        vector<Term> u; u.reserve(v.size());
        for(auto &x:v){
            if(!u.empty() && u.back().b==x.b && u.back().c==x.c && u.back().d==x.d){
                u.back().a += x.a;
                if(u.back().a==0) u.pop_back();
            }else u.push_back(x);
        }
        t.swap(u);
    }
    Poly operator+(const Poly& o) const{
        Poly r; r.t.reserve(t.size()+o.t.size());
        r.t.insert(r.t.end(), t.begin(), t.end());
        r.t.insert(r.t.end(), o.t.begin(), o.t.end());
        r.simplify(); return r;
    }
    Poly operator-(const Poly& o) const{
        Poly r; r.t.reserve(t.size()+o.t.size());
        r.t.insert(r.t.end(), t.begin(), t.end());
        for(auto x:o.t){ x.a=-x.a; r.t.push_back(x);} r.simplify(); return r;
    }
    Poly operator*(const Poly& o) const{
        Poly r; r.t.reserve(t.size()*o.t.size());
        for(const auto &x:t) for(const auto &y:o.t){
            Term z{ x.a*y.a, x.b+y.b, x.c+y.c, x.d+y.d };
            r.t.push_back(z);
        }
        r.simplify(); return r;
    }
    Poly derivate() const{
        Poly r;
        for(const auto &x:t){
            // derivative of a*x^b*sin^c*cos^d
            // d/dx = a*[ b*x^{b-1}*sin^c*cos^d + c*x^b*sin^{c-1}*cos^{d+1} + d*x^b*sin^{c+1}*cos^{d-1}*(-1) ]
            if(x.b>0){ r.t.push_back({ x.a * x.b, x.b-1, x.c, x.d }); }
            if(x.c>0){ r.t.push_back({ x.a * x.c, x.b, x.c-1, x.d+1 }); }
            if(x.d>0){ r.t.push_back({ -x.a * x.d, x.b, x.c+1, x.d-1 }); }
        }
        r.simplify(); return r;
    }
    bool is_zero() const { return t.empty(); }
    string to_string_inner() const{
        if(t.empty()) return string("0");
        // sort for output: by b,c,d desc. Terms already in that order due to simplify.
        string s;
        for(size_t i=0;i<t.size();++i){
            const auto &x=t[i];
            long long a= x.a;
            // sign
            if(i==0){ if(a<0) s.push_back('-'); }
            else s += (a<0?"-":"+");
            long long absA = llabs(a);
            // build factor string excluding coefficient sign
            bool hasVar = (x.b||x.c||x.d);
            bool printedCoeff=false;
            if(!hasVar){ // constant term
                s += to_string(absA);
                continue;
            }
            if(absA!=1){ s += to_string(absA); printedCoeff=true; }
            // variables in order: x, sin^k x, cos^k x
            if(x.b){ s += "x"; if(x.b!=1){ s += '^'; s += to_string(x.b);} }
            if(x.c){ s += "sin"; if(x.c!=1){ s += '^'; s += to_string(x.c);} s += "x"; }
            if(x.d){ s += "cos"; if(x.d!=1){ s += '^'; s += to_string(x.d);} s += "x"; }
        }
        return s;
    }
};

struct Frac{ // p/q
    Poly p,q;
    Frac(){}
    explicit Frac(long long v){ p=Poly::from_const(v); q=Poly::from_const(1); }
    explicit Frac(const Term& t){ p=Poly(); p.t.push_back(t); p.simplify(); q=Poly::from_const(1);}    
    Frac(const Poly& _p,const Poly& _q){ p=_p; q=_q; }
    Frac operator+(const Frac&o)const{ return Frac(p*o.q + q*o.p, q*o.q); }
    Frac operator-(const Frac&o)const{ return Frac(p*o.q - q*o.p, q*o.q); }
    Frac operator*(const Frac&o)const{ return Frac(p*o.p, q*o.q); }
    Frac operator/(const Frac&o)const{ return Frac(p*o.q, q*o.p); }
    Frac derivate() const{ // (p/q)' = (p'*q - q'*p)/(q*q)
        Poly pd = p.derivate();
        Poly qd = q.derivate();
        return Frac(pd*q - qd*p, q*q);
    }
    string to_string_frac() const{
        // special cases
        if(p.is_zero()) return string("0");
        // if q == 1
        if(q.t.size()==1 && q.t[0].a==1 && q.t[0].b==0 && q.t[0].c==0 && q.t[0].d==0){
            return p.to_string_inner();
        }
        string s1 = p.to_string_inner();
        string s2 = q.to_string_inner();
        auto need_paren=[&](const Poly& P){ return P.t.size()>1; };
        string out;
        if(need_paren(p)) out += '(' + s1 + ')'; else out += s1;
        out += '/';
        if(need_paren(q)) out += '(' + s2 + ')'; else out += s2;
        return out;
    }
};

// Parser
struct Parser{
    const string s; int n; int i=0;
    Parser(const string&_s):s(_s),n((int)_s.size()){}
    bool end() const { return i>=n; }
    char peek() const { return i<n?s[i]:0; }
    char get(){ return i<n?s[i++]:0; }
    void skip(){ while(i<n && isspace((unsigned char)s[i])) ++i; }

    // expression -> term ((+|-) term)*
    Frac parse_expression(){
        Frac v = parse_term();
        while(!end()){
            char c=peek();
            if(c=='+'){ get(); Frac w=parse_term(); v = v + w; }
            else if(c=='-'){ get(); Frac w=parse_term(); v = v - w; }
            else break;
        }
        return v;
    }
    // term -> factor ((*|/) factor)*
    Frac parse_term(){
        Frac v = parse_factor();
        while(!end()){
            char c=peek();
            if(c=='*'){ get(); Frac w=parse_factor(); v = v * w; }
            else if(c=='/'){ get(); Frac w=parse_factor(); v = v / w; }
            else break;
        }
        return v;
    }
    // factor -> primary | -factor
    Frac parse_factor(){
        if(peek()=='-'){ get(); Frac f = parse_factor(); return Frac(0) - f; }
        return parse_primary();
    }
    // primary -> number | monomial | (expression)
    Frac parse_primary(){
        if(peek()=='('){ get(); Frac v = parse_expression(); if(peek()==')') get(); return v; }
        // monomial like x^b sinx^c cosx^d (multiplicative concatenation not allowed except via *)
        // But input terms match output style, so monomial is one of: x^k, sinx^k, cosx^k or product without explicit *? Problem says items are written like ax^b sin^c x cos^d x with multiplication omitted between coefficient and symbol, but in expression level, multiplication uses *.
        // However samples show things like x, sinx, cos^2x etc. We'll parse a single atomic symbol possibly with exponent.
        // Also allow coefficient directly in front of variable without *, but per problem, term coefficient and letter should not have '*'; but in expression format, that only occurs inside a single term, which is a primary. So handle optional leading integer coefficient.

        // Attempt to parse a term: [int]? [x[^k]?]? [sinx[^k]?]? [cosx[^k]?]?
        long long coef=1;
        int b=0,c=0,d=0;
        // optional integer coefficient (no sign here)
        bool had_num=false;
        if(isdigit((unsigned char)peek())) { coef = parse_number(); had_num=true; }
        bool any=false;
        // parse blocks x, sin^k x, cos^k x in any order, no repetition expected
        while(true){
            int exp;
            if(try_x(exp)){ b += exp; any=true; continue; }
            if(try_sin(exp)){ c += exp; any=true; continue; }
            if(try_cos(exp)){ d += exp; any=true; continue; }
            break;
        }
        if(any){
            Term t{coef, b,c,d};
            Poly p; p.t.push_back(t); p.simplify();
            Poly q=Poly::from_const(1);
            return Frac(p,q);
        }
        // if parsed a pure number
        if(had_num){ return Frac(coef); }
        // unknown token
        return Frac(0);
    }

    long long parse_number(){ long long v=0; while(i<n && isdigit((unsigned char)s[i])){ v = v*10 + (s[i]-'0'); ++i;} return v; }
    bool match_word(const char* w){ int L=strlen(w); if(i+L<=n && s.compare(i,L,w)==0){ i+=L; return true;} return false; }
    int parse_optional_number(){ long long e=0; if(i<n && isdigit((unsigned char)s[i])){ e=parse_number(); } return (int)e; }
    int parse_optional_exp_after_caret(){ if(peek()=='^'){ get(); int e=parse_optional_number(); if(e==0) e=1; return e; } return 1; }
    bool try_x(int &exp){ if(peek()=='x'){ get(); exp = parse_optional_exp_after_caret(); return true;} return false; }
    bool try_sin(int &exp){ int sav=i; if(match_word("sin")){
            int e = 1;
            if(peek()=='^'){ get(); int t = parse_optional_number(); if(t==0) t=1; e=t; }
            if(peek()=='x'){ get(); exp=e; return true; }
            // rollback if not followed by x
            i=sav; return false;
        } return false; }
    bool try_cos(int &exp){ int sav=i; if(match_word("cos")){
            int e = 1;
            if(peek()=='^'){ get(); int t = parse_optional_number(); if(t==0) t=1; e=t; }
            if(peek()=='x'){ get(); exp=e; return true; }
            i=sav; return false;
        } return false; }
};

int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    string str; if(!(cin>>str)) return 0;
    Parser P(str);
    Frac f = P.parse_expression();
    Frac d = f.derivate();
    cout<<f.to_string_frac()<<"\n"<<d.to_string_frac()<<"\n";
    return 0;
}
